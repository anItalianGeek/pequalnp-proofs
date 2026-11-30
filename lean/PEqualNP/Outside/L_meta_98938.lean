import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.ReadOnceFormula
import PEqualNP.Defs.MetaComplexityLgpMono

namespace PEqualNP.Outside.L_meta_98938_aux

open PEqualNP.CircuitLowerBounds PEqualNP.ReadOnceFormula

/-- value of wire `i` after the gates `gs`, on the input `y`. -/
def val {n : ℕ} (y : Fin n → Bool) (gs : List Gate) (i : ℕ) : Bool :=
  (Circuit.wires ⟨gs, 0⟩ (List.ofFn y)).getD i false

theorem wires_snoc (gs : List Gate) (g : Gate) (x : List Bool) (o o' : ℕ) :
    Circuit.wires ⟨gs ++ [g], o⟩ x =
      Circuit.wires ⟨gs, o'⟩ x ++
        [g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨gs, o'⟩ x).getD i false)] := by
  simp [Circuit.wires, List.foldl_append]

theorem wires_length (gs : List Gate) (x : List Bool) (o : ℕ) :
    (Circuit.wires ⟨gs, o⟩ x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    rw [wires_snoc gs g x o o]
    simp [ih]; omega

theorem val_snoc_lt {n : ℕ} (y : Fin n → Bool) (gs : List Gate) (g : Gate) (i : ℕ)
    (h : i < n + gs.length) : val y (gs ++ [g]) i = val y gs i := by
  unfold val
  rw [wires_snoc gs g _ 0 0, List.getD_append]
  simpa [wires_length] using h

theorem val_snoc_eq {n : ℕ} (y : Fin n → Bool) (gs : List Gate) (g : Gate) :
    val y (gs ++ [g]) (n + gs.length) = g.op.eval (g.inputs.map fun i => val y gs i) := by
  unfold val
  rw [wires_snoc gs g _ 0 0]
  rw [List.getD_append_right _ _ _ _ (by simp [wires_length])]
  simp [wires_length]

theorem val_append_lt {n : ℕ} (y : Fin n → Bool) (gs t : List Gate) (i : ℕ)
    (h : i < n + gs.length) : val y (gs ++ t) i = val y gs i := by
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t g ih =>
    rw [← List.append_assoc, val_snoc_lt y _ g i (by simp; omega), ih]

theorem val_input {n : ℕ} (y : Fin n → Bool) (gs : List Gate) (i : Fin n) :
    val y gs i.val = y i := by
  rw [show gs = [] ++ gs by simp, val_append_lt y [] gs i.val (by simp)]
  simp [val, Circuit.wires]

/-- a gate list of binary AND / OR gates. -/
def Mono (gs : List Gate) : Prop :=
  ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

theorem mono_append {a b : List Gate} (ha : Mono a) (hb : Mono b) : Mono (a ++ b) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact ha g h
  · exact hb g h

theorem mono_single (op : GateOp) (h : op = GateOp.and ∨ op = GateOp.or) (a b : ℕ) :
    Mono [⟨op, [a, b]⟩] := by
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact ⟨h, by simp⟩

def gop : Op → GateOp
  | Op.and => GateOp.and
  | Op.or => GateOp.or

theorem gop_mono (o : Op) : gop o = GateOp.and ∨ gop o = GateOp.or := by
  cases o <;> simp [gop]

theorem gop_eval (o : Op) (a b : Bool) :
    (gop o).eval [a, b] = (match o with | Op.and => a && b | Op.or => a || b) := by
  cases o <;> simp [gop, GateOp.eval]

/-- binary gate on two wires, appended. -/
def emit (n : ℕ) (gs : List Gate) (op : GateOp) (a b : ℕ) : List Gate × ℕ :=
  (gs ++ [⟨op, [a, b]⟩], n + gs.length)

/-- compile a formula with `|leaves| - 1` gates. -/
def comp (n : ℕ) : Formula n → List Gate → List Gate × ℕ
  | Formula.leaf i, gs => (gs, i.val)
  | Formula.node o l r, gs =>
      let p := comp n l gs
      let q := comp n r p.1
      emit n q.1 (gop o) p.2 q.2

theorem comp_spec {n : ℕ} (s : Formula n) (gs : List Gate) :
    ∃ t, (comp n s gs).1 = gs ++ t ∧ Mono t ∧ t.length + 1 = s.leaves.length ∧
      (comp n s gs).2 < n + (comp n s gs).1.length ∧
      ∀ y : Fin n → Bool, val y (comp n s gs).1 (comp n s gs).2 = s.eval y := by
  induction s generalizing gs with
  | leaf i =>
    refine ⟨[], by simp [comp], by intro g hg; simp at hg, by simp [Formula.leaves], ?_, ?_⟩
    · simp [comp]; omega
    · intro y; simp [comp, Formula.eval, val_input]
  | node o l r ihl ihr =>
    obtain ⟨t1, h1, m1, c1, w1, v1⟩ := ihl gs
    obtain ⟨t2, h2, m2, c2, w2, v2⟩ := ihr (comp n l gs).1
    refine ⟨t1 ++ t2 ++ [⟨gop o, [(comp n l gs).2, (comp n r (comp n l gs).1).2]⟩], ?_, ?_, ?_, ?_, ?_⟩
    · show (comp n r (comp n l gs).1).1 ++ _ = _
      rw [h2, h1]; simp
    · exact mono_append (mono_append m1 m2) (mono_single _ (gop_mono o) _ _)
    · simp [Formula.leaves]; omega
    · simp [comp, emit]
    · intro y
      simp only [comp, emit]
      rw [val_snoc_eq]
      have e1 : val y (comp n r (comp n l gs).1).1 (comp n l gs).2 = l.eval y := by
        rw [h2, val_append_lt y _ t2 _ w1, v1]
      simp only [List.map_cons, List.map_nil, e1, v2, gop_eval]
      cases o <;> rfl


/-! ## optional wires -/

def oval {n : ℕ} (y : Fin n → Bool) (gs : List Gate) (d : Bool) : Option ℕ → Bool
  | none => d
  | some w => val y gs w

@[local simp] theorem oval_none {n : ℕ} (y : Fin n → Bool) (gs : List Gate) (d : Bool) :
    oval y gs d none = d := rfl
@[local simp] theorem oval_some {n : ℕ} (y : Fin n → Bool) (gs : List Gate) (d : Bool) (w : ℕ) :
    oval y gs d (some w) = val y gs w := rfl

def OKw (m : ℕ) : Option ℕ → Prop
  | none => True
  | some w => w < m

theorem ok_mono {m m' : ℕ} {a : Option ℕ} (h : OKw m a) (hm : m ≤ m') : OKw m' a := by
  cases a with
  | none => trivial
  | some w => exact lt_of_lt_of_le h hm

theorem oval_append {n : ℕ} (y : Fin n → Bool) (gs t : List Gate) (d : Bool) (a : Option ℕ)
    (h : OKw (n + gs.length) a) : oval y (gs ++ t) d a = oval y gs d a := by
  cases a with
  | none => rfl
  | some w => exact val_append_lt y gs t w h

/-- combine an optional wire with a wire: no gate when the optional wire is absent. -/
def comb (n : ℕ) (gs : List Gate) (op : GateOp) : Option ℕ → ℕ → List Gate × ℕ
  | none, b => (gs, b)
  | some a, b => emit n gs op a b

theorem comb_spec {n : ℕ} (gs : List Gate) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (a : Option ℕ) (b : ℕ) (ha : OKw (n + gs.length) a) (hb : b < n + gs.length) :
    ∃ t, (comb n gs op a b).1 = gs ++ t ∧ Mono t ∧ t.length = (if a.isSome then 1 else 0) ∧
      (comb n gs op a b).2 < n + (comb n gs op a b).1.length := by
  cases a with
  | none => exact ⟨[], by simp [comb], by intro g hg; simp at hg, by simp, by simpa [comb] using hb⟩
  | some w =>
    refine ⟨[⟨op, [w, b]⟩], by simp [comb, emit], mono_single op hop w b, by simp, ?_⟩
    simp [comb, emit]

theorem comb_and_val {n : ℕ} (y : Fin n → Bool) (gs : List Gate) (a : Option ℕ) (b : ℕ)
    (ha : OKw (n + gs.length) a) (_hb : b < n + gs.length) :
    val y (comb n gs GateOp.and a b).1 (comb n gs GateOp.and a b).2 =
      (oval y gs true a && val y gs b) := by
  cases a with
  | none => simp [comb, oval]
  | some w =>
    simp only [comb, emit]
    rw [val_snoc_eq]
    simp [GateOp.eval, oval]

theorem comb_or_val {n : ℕ} (y : Fin n → Bool) (gs : List Gate) (a : Option ℕ) (b : ℕ)
    (ha : OKw (n + gs.length) a) (_hb : b < n + gs.length) :
    val y (comb n gs GateOp.or a b).1 (comb n gs GateOp.or a b).2 =
      (oval y gs false a || val y gs b) := by
  cases a with
  | none => simp [comb, oval]
  | some w =>
    simp only [comb, emit]
    rw [val_snoc_eq]
    simp [GateOp.eval, oval]

/-! ## the state machine along the path of `x` -/

abbrev St := List Gate × Option ℕ × Option ℕ × Option ℕ

abbrev St.gs (st : St) : List Gate := st.1
abbrev St.rho (st : St) : Option ℕ := st.2.1
abbrev St.A (st : St) : Option ℕ := st.2.2.1
abbrev St.P (st : St) : Option ℕ := st.2.2.2

@[local simp] theorem gs_mk (gs : List Gate) (tail : Option ℕ × Option ℕ × Option ℕ) :
    St.gs (gs, tail) = gs := rfl
@[local simp] theorem rho_mk (gs : List Gate) (r a p : Option ℕ) :
    St.rho (gs, r, a, p) = r := rfl
@[local simp] theorem A_mk (gs : List Gate) (r a p : Option ℕ) :
    St.A (gs, r, a, p) = a := rfl
@[local simp] theorem P_mk (gs : List Gate) (r a p : Option ℕ) :
    St.P (gs, r, a, p) = p := rfl

def St.OK (n : ℕ) (st : St) : Prop :=
  Mono st.gs ∧ OKw (n + st.gs.length) st.rho ∧ OKw (n + st.gs.length) st.A ∧
    OKw (n + st.gs.length) st.P

/-- the three values `R`, `A`, `P` of a state. -/
def St.R {n : ℕ} (st : St) (y : Fin n → Bool) : Bool := oval y st.gs false st.rho
def St.Av {n : ℕ} (st : St) (y : Fin n → Bool) : Bool := oval y st.gs true st.A
def St.Pv {n : ℕ} (st : St) (y : Fin n → Bool) : Bool := oval y st.gs true st.P

def flags (st : St) : Bool × Bool × Bool := (st.rho.isSome, st.A.isSome, st.P.isSome)

def flush (n : ℕ) (st : St) : St :=
  match st.P with
  | none => st
  | some p =>
    let r : List Gate × Option ℕ :=
      match st.rho with
      | none => (st.gs, none)
      | some w => ((emit n st.gs GateOp.and w p).1, some (emit n st.gs GateOp.and w p).2)
    let a := comb n r.1 GateOp.and st.A p
    ⟨a.1, r.2, some a.2, none⟩

def bnat (b : Bool) : ℕ := if b then 1 else 0

def aFlush : Bool × Bool × Bool → ℕ × (Bool × Bool × Bool)
  | (r, a, p) => if p then (bnat r + bnat a, (r, true, false)) else (0, (r, a, p))

theorem flush_spec {n : ℕ} (st : St) (h : st.OK n) :
    ∃ t, (flush n st).gs = st.gs ++ t ∧ (flush n st).OK n ∧
      t.length = (aFlush (flags st)).1 ∧ flags (flush n st) = (aFlush (flags st)).2 ∧
      ∀ y : Fin n → Bool, (flush n st).R y = (st.R y && st.Pv y) ∧
        (flush n st).Av y = (st.Av y && st.Pv y) ∧ (flush n st).Pv y = true := by
  obtain ⟨hm, hr, ha, hp⟩ := h
  rcases st with ⟨gs, rho, A, P⟩
  cases P with
  | none =>
    refine ⟨[], by simp [flush], ⟨hm, hr, ha, hp⟩, by simp [aFlush, flags], by simp [aFlush, flags, flush], ?_⟩
    intro y
    simp [flush, St.R, St.Av, St.Pv, oval]
  | some p =>
    simp only [OKw] at hp
    cases rho with
    | none =>
      obtain ⟨t, ht, mt, lt, wt⟩ := comb_spec (n := n) gs GateOp.and (Or.inl rfl) A p ha hp
      refine ⟨t, by simp only [flush]; exact ht, ⟨?_, trivial, ?_, trivial⟩, ?_, ?_, ?_⟩
      · simp only [flush]; rw [ht]; exact mono_append hm mt
      · simp only [flush, OKw]; exact wt
      · simp [aFlush, flags, lt, bnat]; cases A <;> simp
      · simp [aFlush, flags, flush]
      · intro y
        refine ⟨by simp [flush, St.R, St.Pv], ?_, by simp [flush, St.Pv]⟩
        simp only [flush, St.Av, St.Pv, gs_mk, A_mk, P_mk, oval_some]
        rw [comb_and_val y gs A p ha hp]
    | some w =>
      simp only [OKw] at hr
      have hl : n + gs.length < n + (emit n gs GateOp.and w p).1.length := by simp [emit]
      obtain ⟨t, ht, mt, lt, wt⟩ := comb_spec (n := n) (emit n gs GateOp.and w p).1 GateOp.and
        (Or.inl rfl) A p (ok_mono ha hl.le) (lt_trans hp hl)
      have hE : (emit n gs GateOp.and w p).1 = gs ++ [⟨GateOp.and, [w, p]⟩] := rfl
      refine ⟨⟨GateOp.and, [w, p]⟩ :: t, ?_, ⟨?_, ?_, ?_, trivial⟩, ?_, ?_, ?_⟩
      · simp only [flush]; rw [ht, hE]; simp
      · simp only [flush]; rw [ht, hE]
        exact mono_append (mono_append hm (mono_single _ (Or.inl rfl) w p)) mt
      · simp only [flush, OKw]; rw [ht]; simp [emit]
      · simp only [flush, OKw]; exact wt
      · simp [aFlush, flags, lt, bnat]; cases A <;> simp
      · simp [aFlush, flags, flush]
      · intro y
        have e0 : val y (comb n (emit n gs GateOp.and w p).1 GateOp.and A p).1
            (emit n gs GateOp.and w p).2 = (val y gs w && val y gs p) := by
          rw [ht, val_append_lt y _ t _ (by simp [emit])]
          simp only [emit]; rw [val_snoc_eq]; simp [GateOp.eval]
        refine ⟨?_, ?_, by simp [flush, St.Pv]⟩
        · simp only [flush, St.R, St.Pv, gs_mk, rho_mk, P_mk, oval_some]; rw [e0]
        · simp only [flush, St.Av, St.Pv, gs_mk, A_mk, P_mk, oval_some]
          rw [comb_and_val y _ A p (ok_mono ha hl.le) (lt_trans hp hl), hE,
            oval_append y gs _ true A ha, val_append_lt y gs _ p hp]


def stepOr (n : ℕ) (st : St) (sw : ℕ) : St :=
  let f := flush n st
  let r := comb n f.gs GateOp.or f.rho sw
  ⟨r.1, some r.2, f.A, none⟩

def stepAnd (n : ℕ) (st : St) (sw : ℕ) : St :=
  let r := comb n st.gs GateOp.and st.P sw
  ⟨r.1, st.rho, st.A, some r.2⟩

def aStep : Op → Bool × Bool × Bool → ℕ × (Bool × Bool × Bool)
  | Op.and, (r, a, p) => (bnat p, (r, a, true))
  | Op.or, f => ((aFlush f).1 + bnat (aFlush f).2.1, (true, (aFlush f).2.2.1, false))

theorem stepAnd_spec {n : ℕ} (st : St) (h : st.OK n) (sw : ℕ) (hw : sw < n + st.gs.length) :
    ∃ t, (stepAnd n st sw).gs = st.gs ++ t ∧ (stepAnd n st sw).OK n ∧
      t.length = (aStep Op.and (flags st)).1 ∧ flags (stepAnd n st sw) = (aStep Op.and (flags st)).2 ∧
      ∀ y : Fin n → Bool, (stepAnd n st sw).R y = st.R y ∧ (stepAnd n st sw).Av y = st.Av y ∧
        (stepAnd n st sw).Pv y = (st.Pv y && val y st.gs sw) := by
  obtain ⟨hm, hr, ha, hp⟩ := h
  obtain ⟨t, ht, mt, lt, wt⟩ := comb_spec (n := n) st.gs GateOp.and (Or.inl rfl) st.P sw hp hw
  have hle : n + st.gs.length ≤ n + (comb n st.gs GateOp.and st.P sw).1.length := by rw [ht]; simp
  refine ⟨t, ht, ⟨?_, ok_mono hr hle, ok_mono ha hle, wt⟩, ?_, ?_, ?_⟩
  · show Mono (comb n st.gs GateOp.and st.P sw).1
    rw [ht]; exact mono_append hm mt
  · rcases st with ⟨gs, rho, A, P⟩
    cases P <;> simpa [aStep, flags, bnat] using lt
  · simp [aStep, flags, stepAnd]
  · intro y
    refine ⟨?_, ?_, ?_⟩
    · show oval y (comb n st.gs GateOp.and st.P sw).1 false st.rho = _
      rw [ht, oval_append y _ t _ _ hr]; rfl
    · show oval y (comb n st.gs GateOp.and st.P sw).1 true st.A = _
      rw [ht, oval_append y _ t _ _ ha]; rfl
    · show val y (comb n st.gs GateOp.and st.P sw).1 (comb n st.gs GateOp.and st.P sw).2 = _
      rw [comb_and_val y st.gs st.P sw hp hw]; rfl

theorem stepOr_spec {n : ℕ} (st : St) (h : st.OK n) (sw : ℕ) (hw : sw < n + st.gs.length) :
    ∃ t, (stepOr n st sw).gs = st.gs ++ t ∧ (stepOr n st sw).OK n ∧
      t.length = (aStep Op.or (flags st)).1 ∧ flags (stepOr n st sw) = (aStep Op.or (flags st)).2 ∧
      ∀ y : Fin n → Bool, (stepOr n st sw).R y = ((st.R y && st.Pv y) || val y st.gs sw) ∧
        (stepOr n st sw).Av y = (st.Av y && st.Pv y) ∧ (stepOr n st sw).Pv y = true := by
  obtain ⟨t1, h1, ok1, l1, f1, v1⟩ := flush_spec st h
  obtain ⟨hm, hr, ha, hp⟩ := ok1
  have hw' : sw < n + (flush n st).gs.length := by rw [h1]; simp; omega
  obtain ⟨t2, h2, m2, l2, w2⟩ := comb_spec (n := n) (flush n st).gs GateOp.or (Or.inr rfl)
    (flush n st).rho sw hr hw'
  have hle : n + (flush n st).gs.length ≤ n + (comb n (flush n st).gs GateOp.or (flush n st).rho sw).1.length := by
    rw [h2]; simp
  refine ⟨t1 ++ t2, ?_, ⟨?_, w2, ok_mono ha hle, trivial⟩, ?_, ?_, ?_⟩
  · show (comb n (flush n st).gs GateOp.or (flush n st).rho sw).1 = _
    rw [h2, h1]; simp
  · show Mono (comb n (flush n st).gs GateOp.or (flush n st).rho sw).1
    rw [h2]; exact mono_append hm m2
  · rw [List.length_append, l1, l2]
    have : (flush n st).rho.isSome = (aFlush (flags st)).2.1 := by rw [← f1]; rfl
    simp [aStep, this, bnat]
  · have e : flags (flush n st) = (aFlush (flags st)).2 := f1
    simp only [flags, stepOr, aStep] at e ⊢
    rw [← e]; simp
  · intro y
    obtain ⟨vr, va, vp⟩ := v1 y
    refine ⟨?_, ?_, rfl⟩
    · show val y (comb n (flush n st).gs GateOp.or (flush n st).rho sw).1
        (comb n (flush n st).gs GateOp.or (flush n st).rho sw).2 = _
      rw [comb_or_val y _ _ sw hr hw']
      have : val y (flush n st).gs sw = val y st.gs sw := by rw [h1, val_append_lt y _ t1 _ hw]
      rw [this]
      show ((flush n st).R y || _) = _
      rw [vr]
    · show oval y (comb n (flush n st).gs GateOp.or (flush n st).rho sw).1 true (flush n st).A = _
      rw [h2, oval_append y _ t2 _ _ ha]
      exact va

def step (n : ℕ) (o : Op) (s : Formula n) (st : St) : St :=
  let c := comp n s st.gs
  match o with
  | Op.and => stepAnd n ⟨c.1, st.rho, st.A, st.P⟩ c.2
  | Op.or => stepOr n ⟨c.1, st.rho, st.A, st.P⟩ c.2

theorem comp_state {n : ℕ} (s : Formula n) (st : St) (h : st.OK n) :
    ∃ t, (comp n s st.gs).1 = st.gs ++ t ∧ t.length + 1 = s.leaves.length ∧
      (St.OK n ⟨(comp n s st.gs).1, st.rho, st.A, st.P⟩) ∧
      (comp n s st.gs).2 < n + (comp n s st.gs).1.length ∧
      ∀ y : Fin n → Bool, val y (comp n s st.gs).1 (comp n s st.gs).2 = s.eval y ∧
        St.R ⟨(comp n s st.gs).1, st.rho, st.A, st.P⟩ y = st.R y ∧
        St.Av ⟨(comp n s st.gs).1, st.rho, st.A, st.P⟩ y = st.Av y ∧
        St.Pv ⟨(comp n s st.gs).1, st.rho, st.A, st.P⟩ y = st.Pv y := by
  obtain ⟨hm, hr, ha, hp⟩ := h
  obtain ⟨t, ht, mt, lt, wt, vt⟩ := comp_spec s st.gs
  have hle : n + st.gs.length ≤ n + (comp n s st.gs).1.length := by rw [ht]; simp
  refine ⟨t, ht, lt, ⟨?_, ok_mono hr hle, ok_mono ha hle, ok_mono hp hle⟩, wt, ?_⟩
  · show Mono (comp n s st.gs).1
    rw [ht]; exact mono_append hm mt
  · intro y
    refine ⟨vt y, ?_, ?_, ?_⟩
    · show oval y (comp n s st.gs).1 false st.rho = _
      rw [ht, oval_append y _ t _ _ hr]; rfl
    · show oval y (comp n s st.gs).1 true st.A = _
      rw [ht, oval_append y _ t _ _ ha]; rfl
    · show oval y (comp n s st.gs).1 true st.P = _
      rw [ht, oval_append y _ t _ _ hp]; rfl

theorem step_and_eq {n : ℕ} (s : Formula n) (st : St) :
    step n Op.and s st = stepAnd n ⟨(comp n s st.gs).1, st.rho, st.A, st.P⟩ (comp n s st.gs).2 := rfl
theorem step_or_eq {n : ℕ} (s : Formula n) (st : St) :
    step n Op.or s st = stepOr n ⟨(comp n s st.gs).1, st.rho, st.A, st.P⟩ (comp n s st.gs).2 := rfl

/-- one step along the path: cost, flags and values. -/
theorem step_spec {n : ℕ} (o : Op) (s : Formula n) (st : St) (h : st.OK n) :
    ∃ t, (step n o s st).gs = st.gs ++ t ∧ (step n o s st).OK n ∧
      t.length + 1 = s.leaves.length + (aStep o (flags st)).1 ∧
      flags (step n o s st) = (aStep o (flags st)).2 ∧
      ∀ y : Fin n → Bool,
        (match o with
         | Op.and => (step n o s st).R y = st.R y ∧ (step n o s st).Av y = st.Av y ∧
            (step n o s st).Pv y = (st.Pv y && s.eval y)
         | Op.or => (step n o s st).R y = ((st.R y && st.Pv y) || s.eval y) ∧
            (step n o s st).Av y = (st.Av y && st.Pv y) ∧ (step n o s st).Pv y = true) := by
  obtain ⟨t0, h0, l0, ok0, w0, v0⟩ := comp_state s st h
  have fl : flags (⟨(comp n s st.gs).1, st.rho, st.A, st.P⟩ : St) = flags st := rfl
  cases o with
  | and =>
    rw [step_and_eq]
    obtain ⟨t1, h1, ok1, l1, f1, v1⟩ := stepAnd_spec _ ok0 _ w0
    refine ⟨t0 ++ t1, ?_, ok1, ?_, ?_, ?_⟩
    · rw [h1]; simp [h0]
    · rw [List.length_append, l1, fl]; omega
    · rw [f1, fl]
    · intro y
      obtain ⟨a, b, c⟩ := v1 y
      obtain ⟨e, r, av, pv⟩ := v0 y
      exact ⟨a.trans r, b.trans av, by rw [c, pv, e]⟩
  | or =>
    rw [step_or_eq]
    obtain ⟨t1, h1, ok1, l1, f1, v1⟩ := stepOr_spec _ ok0 _ w0
    refine ⟨t0 ++ t1, ?_, ok1, ?_, ?_, ?_⟩
    · rw [h1]; simp [h0]
    · rw [List.length_append, l1, fl]; omega
    · rw [f1, fl]
    · intro y
      obtain ⟨a, b, c⟩ := v1 y
      obtain ⟨e, r, av, pv⟩ := v0 y
      exact ⟨by rw [a, r, pv, e], by rw [b, av, pv], c⟩

/-! ## Counting the additional gates on the path -/

def aRun (l : List Op) : ℕ × (Bool × Bool × Bool) :=
  l.foldl (fun (k, f) o => (k + (aStep o f).1, (aStep o f).2)) (0, (false, false, false))

theorem aRun_snoc (l : List Op) (o : Op) :
    aRun (l ++ [o]) = ((aRun l).1 + (aStep o (aRun l).2).1, (aStep o (aRun l).2).2) := by
  simp [aRun, List.foldl_append]

def lastCost : Bool × Bool × Bool → ℕ
  | (r, a, p) => (aFlush (r, a, p)).1 + bnat (a || p) + bnat r

def edge : Option Op → Op → ℕ
  | some Op.or, Op.and => 1
  | _, _ => 0

def trans : List Op → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => edge (some a) b + trans (b :: l)

theorem trans_snoc (l : List Op) (o : Op) :
    trans (l ++ [o]) = trans l + edge l.getLast? o := by
  induction l with
  | nil => simp [trans, edge]
  | cons a l ih =>
    cases l with
    | nil => simp [trans]
    | cons b l =>
      change edge (some a) b + trans ((b :: l) ++ [o]) =
        edge (some a) b + trans (b :: l) + edge (a :: b :: l).getLast? o
      rw [ih, List.getLast?_cons_cons]
      omega

def flagShape (f : Bool × Bool × Bool) (last : Option Op) : Prop :=
  match last with
  | none => f.1 = false ∧ f.2.2 = false
  | some Op.and => f.2.2 = true
  | some Op.or => f.1 = true ∧ f.2.2 = false

theorem step_flagShape (o : Op) (f : Bool × Bool × Bool) :
    flagShape (aStep o f).2 (some o) := by
  rcases f with ⟨r, a, p⟩
  cases o <;> simp [flagShape, aStep]

theorem step_cost (o : Op) (f : Bool × Bool × Bool) (last : Option Op)
    (h : flagShape f last) :
    (aStep o f).1 + lastCost (aStep o f).2 = lastCost f + 1 + edge last o := by
  rcases f with ⟨r, a, p⟩
  cases last with
  | none =>
    cases o <;> cases r <;> cases a <;> cases p <;>
      simp_all [flagShape, aStep, lastCost, aFlush, bnat, edge]
  | some prev =>
    cases prev <;> cases o <;> cases r <;> cases a <;> cases p <;>
      simp_all [flagShape, aStep, lastCost, aFlush, bnat, edge]

theorem run_count (l : List Op) :
    flagShape (aRun l).2 l.getLast? ∧
      (aRun l).1 + lastCost (aRun l).2 = l.length + trans l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨⟨rfl, rfl⟩, rfl⟩
  | append_singleton l o ih =>
    obtain ⟨shape, cnt⟩ := ih
    have h := step_cost o (aRun l).2 l.getLast? shape
    rw [aRun_snoc, trans_snoc]
    constructor
    · simpa using step_flagShape o (aRun l).2
    · simp only [List.length_append, List.length_singleton]
      omega

theorem merge_head (a : Op) (l : List Op) : (merge (a :: l)).head? = some a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    by_cases h : a = b
    · subst b
      simpa [merge] using ih a
    · simp [merge, h]

theorem merge_drop_count (l : List Op) : ((merge l).drop 1).count Op.and = trans l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      by_cases h : a = b
      · subst b
        rw [merge, ite_eq_left rfl, ih]
        cases a <;> simp [trans, edge]
      · obtain ⟨t, ht⟩ : ∃ t, merge (b :: l) = b :: t := by
          cases he : merge (b :: l) with
          | nil => simpa [he] using merge_head b l
          | cons c t =>
            have hc : c = b := by simpa [he] using merge_head b l
            exact ⟨t, by rw [hc]⟩
        rw [merge, ite_eq_right h, List.drop_succ_cons, List.drop_zero, ht]
        rw [ht, List.drop_succ_cons, List.drop_zero] at ih
        cases a <;> cases b <;> simp_all [trans, edge]; omega

/-! ## Walking the formula and tracking its two evaluations -/

def empty : St := ⟨[], none, none, none⟩

def walk {n : ℕ} (x : Fin n) : Formula n → St
  | .leaf _ => empty
  | .node o l r =>
    if x ∈ l.leaves then step n o r (walk x l)
    else step n o l (walk x r)

def both (o : Op) (a b : Bool) : Bool :=
  match o with
  | .and => a && b
  | .or => a || b

theorem both_comm (o : Op) (a b : Bool) : both o a b = both o b a := by
  cases o <;> simp [both, Bool.and_comm, Bool.or_comm]

theorem eval_node {n : ℕ} (o : Op) (l r : Formula n) (y : Fin n → Bool) :
    (Formula.node o l r).eval y = both o (l.eval y) (r.eval y) := by
  cases o <;> rfl

theorem eval_update_other {n : ℕ} (φ : Formula n) (x : Fin n) (hx : x ∉ φ.leaves)
    (y : Fin n → Bool) : φ.eval (Function.update y x false) = φ.eval y := by
  induction φ with
  | leaf i =>
    simpa only [Formula.eval] using Function.update_of_ne
      (show i ≠ x by simpa [Formula.leaves, eq_comm] using hx) false y
  | node o l r ihl ihr =>
    simp only [Formula.leaves, List.mem_append, not_or] at hx
    simp only [eval_node, ihl hx.1, ihr hx.2]

def St.low {n : ℕ} (st : St) (y : Fin n → Bool) : Bool := st.R y && st.Pv y

def St.full {n : ℕ} (st : St) (x : Fin n) (y : Fin n → Bool) : Bool :=
  st.low y || (y x && st.Av y && st.Pv y)

theorem step_values {n : ℕ} (o : Op) (s : Formula n) (st : St) (h : st.OK n)
    (x : Fin n) (y : Fin n → Bool) :
    (step n o s st).full x y = both o (st.full x y) (s.eval y) ∧
      (step n o s st).low y = both o (st.low y) (s.eval y) := by
  obtain ⟨_, _, _, _, _, vals⟩ := step_spec o s st h
  have hy := vals y
  cases o with
  | and =>
    obtain ⟨er, ea, ep⟩ := hy
    simp only [St.full, St.low, both, er, ea, ep]
    generalize st.R y = r
    generalize st.Av y = a
    generalize st.Pv y = p
    generalize y x = b
    generalize s.eval y = c
    cases r <;> cases a <;> cases p <;> cases b <;> cases c <;> decide
  | or =>
    obtain ⟨er, ea, ep⟩ := hy
    simp only [St.full, St.low, both, er, ea, ep]
    generalize st.R y = r
    generalize st.Av y = a
    generalize st.Pv y = p
    generalize y x = b
    generalize s.eval y = c
    cases r <;> cases a <;> cases p <;> cases b <;> cases c <;> decide

theorem advance_count {n : ℕ} (φ s : Formula n) (x : Fin n) (o : Op) (st : St)
    (h : st.OK n)
    (hc : st.gs.length + (φ.path x).length + 1 = φ.leaves.length + (aRun (φ.path x)).1)
    (hf : flags st = (aRun (φ.path x)).2) :
    (step n o s st).OK n ∧
      (step n o s st).gs.length + (φ.path x ++ [o]).length + 1 =
        φ.leaves.length + s.leaves.length + (aRun (φ.path x ++ [o])).1 ∧
      flags (step n o s st) = (aRun (φ.path x ++ [o])).2 := by
  obtain ⟨t, ht, ho, hl, hflag, _⟩ := step_spec o s st h
  refine ⟨ho, ?_, ?_⟩
  · rw [ht, aRun_snoc, ← hf]
    simp only [List.length_append, List.length_singleton]
    omega
  · rw [hflag, aRun_snoc, hf]

theorem count_split {n : ℕ} {l r : Formula n} {x : Fin n}
    (h : (l.leaves ++ r.leaves).count x = 1) :
    (x ∈ l.leaves ∧ l.leaves.count x = 1 ∧ x ∉ r.leaves) ∨
      (x ∈ r.leaves ∧ r.leaves.count x = 1 ∧ x ∉ l.leaves) := by
  rw [List.count_append] at h
  by_cases hl : x ∈ l.leaves
  · have hp : 0 < l.leaves.count x :=
      Nat.pos_of_ne_zero (fun hz => List.count_eq_zero.mp hz hl)
    have hzero : r.leaves.count x = 0 := by omega
    exact Or.inl ⟨hl, by omega, List.count_eq_zero.mp hzero⟩
  · have hzero : l.leaves.count x = 0 := List.count_eq_zero.mpr hl
    have hc : r.leaves.count x = 1 := by omega
    have hr : x ∈ r.leaves := by
      by_contra hnot
      have := List.count_eq_zero.mpr hnot
      omega
    exact Or.inr ⟨hr, hc, hl⟩

theorem walk_spec {n : ℕ} (φ : Formula n) (x : Fin n) (hx : φ.leaves.count x = 1) :
    (walk x φ).OK n ∧
      (walk x φ).gs.length + (φ.path x).length + 1 = φ.leaves.length + (aRun (φ.path x)).1 ∧
      flags (walk x φ) = (aRun (φ.path x)).2 ∧
      ∀ y : Fin n → Bool, φ.eval y = (walk x φ).full x y ∧
        φ.eval (Function.update y x false) = (walk x φ).low y := by
  induction φ with
  | leaf i =>
    have hi : i = x := by simpa [Formula.leaves, List.count_cons] using hx
    subst i
    refine ⟨⟨?_, trivial, trivial, trivial⟩, rfl, rfl, ?_⟩
    · intro g hg
      simp [walk, empty] at hg
    · intro y
      simp [walk, empty, Formula.eval, St.full, St.low, St.R, St.Av, St.Pv, oval]
  | node o l r ihl ihr =>
    simp only [Formula.leaves] at hx
    rcases count_split hx with ⟨hl, hc, hr⟩ | ⟨hr, hc, hl⟩
    · obtain ⟨hok, hcost, hflag, hv⟩ := ihl hc
      obtain ⟨hnok, hncost, hnflag⟩ := advance_count l r x o (walk x l) hok hcost hflag
      simp only [walk, Formula.path, ite_eq_left hl, Formula.leaves, List.length_append]
      refine ⟨hnok, by simpa only [List.length_append] using hncost, hnflag, ?_⟩
      intro y
      obtain ⟨hv1, hv0⟩ := hv y
      obtain ⟨hnew1, hnew0⟩ := step_values o r (walk x l) hok x y
      simp only [eval_node, hv1, hv0, eval_update_other r x hr y, hnew1, hnew0, and_self]
    · obtain ⟨hok, hcost, hflag, hv⟩ := ihr hc
      obtain ⟨hnok, hncost, hnflag⟩ := advance_count r l x o (walk x r) hok hcost hflag
      simp only [walk, Formula.path, ite_eq_right hl, ite_eq_left hr, Formula.leaves, List.length_append]
      refine ⟨hnok, ?_, hnflag, ?_⟩
      · simp only [List.length_append] at hncost
        omega
      · intro y
        obtain ⟨hv1, hv0⟩ := hv y
        obtain ⟨hnew1, hnew0⟩ := step_values o l (walk x r) hok x y
        rw [eval_node, eval_node, hv1, hv0, eval_update_other l x hl y, hnew1, hnew0]
        exact ⟨both_comm _ _ _, both_comm _ _ _⟩

/-! ## The gates constructed before the output avoid the distinguished input -/

def Avoid (j : ℕ) (gs : List Gate) : Prop :=
  ∀ g ∈ gs, j ∉ g.inputs

def St.clear {n : ℕ} (st : St) (x : Fin n) : Prop :=
  Avoid x.val st.gs ∧ st.rho ≠ some x.val ∧ st.A ≠ some x.val ∧ st.P ≠ some x.val

theorem emit_clear {n : ℕ} (x : Fin n) (gs : List Gate) (op : GateOp) (a b : ℕ)
    (h : Avoid x.val gs) (ha : a ≠ x.val) (hb : b ≠ x.val) :
    Avoid x.val (emit n gs op a b).1 ∧ (emit n gs op a b).2 ≠ x.val := by
  refine ⟨?_, ?_⟩
  · intro g hg
    simp only [emit, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact h g hg
    · simp [Ne.symm ha, Ne.symm hb]
  · change n + gs.length ≠ x.val
    have hx := x.isLt
    omega

theorem comp_clear {n : ℕ} (s : Formula n) (x : Fin n) (hs : x ∉ s.leaves)
    (gs : List Gate) (h : Avoid x.val gs) :
    Avoid x.val (comp n s gs).1 ∧ (comp n s gs).2 ≠ x.val := by
  induction s generalizing gs with
  | leaf i =>
    refine ⟨h, ?_⟩
    intro he
    exact hs (by simp [Formula.leaves, (Fin.ext he : i = x)])
  | node o l r ihl ihr =>
    simp only [Formula.leaves, List.mem_append, not_or] at hs
    obtain ⟨hL, ha⟩ := ihl hs.1 gs h
    obtain ⟨hR, hb⟩ := ihr hs.2 (comp n l gs).1 hL
    exact emit_clear x _ (gop o) _ _ hR ha hb

theorem comb_clear {n : ℕ} (x : Fin n) (gs : List Gate) (op : GateOp) (a : Option ℕ)
    (b : ℕ) (h : Avoid x.val gs) (ha : a ≠ some x.val) (hb : b ≠ x.val) :
    Avoid x.val (comb n gs op a b).1 ∧ (comb n gs op a b).2 ≠ x.val := by
  cases a with
  | none => exact ⟨h, hb⟩
  | some w => exact emit_clear x gs op w b h (fun hw => ha (congrArg some hw)) hb

theorem flush_clear {n : ℕ} (st : St) (x : Fin n) (h : st.clear x) :
    (flush n st).clear x := by
  rcases st with ⟨gs, rho, A, P⟩
  obtain ⟨hg, hr, ha, hp⟩ := h
  cases P with
  | none => exact ⟨hg, hr, ha, hp⟩
  | some p =>
    have hp' : p ≠ x.val := fun he => hp (congrArg some he)
    cases rho with
    | none =>
      obtain ⟨hg', hb⟩ := comb_clear x gs GateOp.and A p hg ha hp'
      exact ⟨hg', by simp [flush], by simpa [flush] using hb, by simp [flush]⟩
    | some r =>
      obtain ⟨hgr, hwr⟩ :=
        emit_clear x gs GateOp.and r p hg (fun he => hr (congrArg some he)) hp'
      obtain ⟨hg', hb⟩ :=
        comb_clear x (emit n gs GateOp.and r p).1 GateOp.and A p hgr ha hp'
      exact ⟨hg', by simpa [flush] using hwr, by simpa [flush] using hb, by simp [flush]⟩

theorem step_clear {n : ℕ} (o : Op) (s : Formula n) (st : St) (x : Fin n)
    (hs : x ∉ s.leaves) (h : st.clear x) : (step n o s st).clear x := by
  obtain ⟨hg, hr, ha, hp⟩ := h
  obtain ⟨hgc, hwc⟩ := comp_clear s x hs st.gs hg
  let c := comp n s st.gs
  let before : St := ⟨c.1, st.rho, st.A, st.P⟩
  cases o with
  | and =>
    obtain ⟨hgn, hwn⟩ := comb_clear x before.gs GateOp.and before.P c.2 hgc hp hwc
    change (stepAnd n before c.2).clear x
    exact ⟨hgn, hr, ha, by simpa [stepAnd] using hwn⟩
  | or =>
    let f := flush n before
    obtain ⟨hgf, hrf, haf, _⟩ := flush_clear before x ⟨hgc, hr, ha, hp⟩
    obtain ⟨hgn, hwn⟩ := comb_clear x f.gs GateOp.or f.rho c.2 hgf hrf hwc
    change (stepOr n before c.2).clear x
    exact ⟨hgn, by simpa [stepOr, f] using hwn, haf, by simp [stepOr]⟩

theorem walk_clear {n : ℕ} (φ : Formula n) (x : Fin n) (hx : φ.leaves.count x = 1) :
    (walk x φ).clear x := by
  induction φ with
  | leaf i => simp [walk, empty, St.clear, Avoid]
  | node o l r ihl ihr =>
    simp only [Formula.leaves] at hx
    rcases count_split hx with ⟨hl, hc, hr⟩ | ⟨hr, hc, hl⟩
    · simpa only [walk, ite_eq_left hl] using step_clear o r (walk x l) x hr (ihl hc)
    · simpa only [walk, ite_eq_right hl] using step_clear o l (walk x r) x hl (ihr hc)

theorem prefix_cone {n : ℕ} (x : Fin n) (pre t : List Gate) (out o : ℕ)
    (h : Avoid x.val pre) (ho : o < n + pre.length) (hx : o ≠ x.val) :
    ∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < n → w ≠ x.val) ∧
      (n ≤ w → ∀ g ∈ (⟨pre ++ t, out⟩ : Circuit).gates[w - n]?,
        ∀ i ∈ g.inputs, i < w → i ∈ S) := by
  let S : Set ℕ := { w | w < n + pre.length ∧ w ≠ x.val }
  refine ⟨S, ⟨ho, hx⟩, ?_⟩
  intro w hw
  obtain ⟨hbound, hneq⟩ : w < n + pre.length ∧ w ≠ x.val := hw
  refine ⟨fun _ => hneq, ?_⟩
  intro hn g hg i hi hw
  change g ∈ (pre ++ t)[w - n]? at hg
  rw [List.getElem?_append_left (by omega)] at hg
  exact ⟨by omega, fun he => h g (List.mem_of_getElem? hg) (he ▸ hi)⟩

/-! ## Final gates and the tapped circuit -/

def finish {n : ℕ} (x : Fin n) (st : St) : Circuit :=
  let a := comb n st.gs GateOp.and st.A x.val
  let r := comb n a.1 GateOp.or st.rho a.2
  ⟨r.1, r.2⟩

theorem finish_spec {n : ℕ} (x : Fin n) (st : St) (h : st.OK n) :
    ∃ t, (finish x st).gates = st.gs ++ t ∧ Mono (finish x st).gates ∧
      t.length = bnat st.A.isSome + bnat st.rho.isSome ∧
      ∀ y : Fin n → Bool, (finish x st).eval (List.ofFn y) = (st.R y || (y x && st.Av y)) := by
  obtain ⟨hm, hr, ha, _⟩ := h
  have hx : x.val < n + st.gs.length := by have := x.isLt; omega
  let a := comb n st.gs GateOp.and st.A x.val
  obtain ⟨t1, h1, hm1, hc1, ha1⟩ := comb_spec st.gs GateOp.and (Or.inl rfl) st.A x.val ha hx
  have hl : n + st.gs.length ≤ n + a.1.length := by
    change n + st.gs.length ≤ n + (comb n st.gs GateOp.and st.A x.val).1.length
    rw [h1]
    simp
  have hr' := ok_mono hr hl
  obtain ⟨t2, h2, hm2, hc2, _⟩ := comb_spec a.1 GateOp.or (Or.inr rfl) st.rho a.2 hr' ha1
  change a.1 = st.gs ++ t1 at h1
  have hg : (finish x st).gates = st.gs ++ (t1 ++ t2) := by
    change (comb n a.1 GateOp.or st.rho a.2).1 = _
    rw [h2, h1, List.append_assoc]
  refine ⟨t1 ++ t2, hg, ?_, ?_, ?_⟩
  · rw [hg]
    exact mono_append hm (mono_append hm1 hm2)
  · simp [List.length_append, hc1, hc2, bnat]
  · intro y
    change val y (comb n a.1 GateOp.or st.rho a.2).1 (comb n a.1 GateOp.or st.rho a.2).2 = _
    rw [comb_or_val y a.1 st.rho a.2 hr' ha1]
    have hval : val y a.1 a.2 = (st.Av y && y x) := by
      exact (comb_and_val y st.gs st.A x.val ha hx).trans (by rw [val_input]; rfl)
    rw [hval, h1, oval_append y st.gs t1 false st.rho hr, Bool.and_comm]
    rfl

theorem flush_flag_effect (f : Bool × Bool × Bool) :
    (aFlush f).2.1 = f.1 ∧ (aFlush f).2.2.1 = (f.2.1 || f.2.2) := by
  rcases f with ⟨r, a, p⟩
  cases p <;> simp [aFlush]

theorem leaves_card {n : ℕ} (φ : Formula n) (h : ReadOnce φ) : φ.leaves.length = n := by
  have hd : φ.leaves.Nodup :=
    List.nodup_iff_count_le_one.mpr (fun x => (h x).le)
  have hall : φ.leaves.toFinset = Finset.univ := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    by_contra hnot
    have hz := List.count_eq_zero.mpr hnot
    have hx := h x
    omega
  rw [← List.toFinset_card_of_nodup hd, hall]
  simp

theorem solve {n : ℕ} (φ : Formula n) (x : Fin n) (hro : ReadOnce φ) (hlo : LowNonconst φ x) :
    ∃ (C : Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧
      C.size ≤ n - 1 + andAbove φ x ∧
      (∀ y : Fin n → Bool, C.eval (List.ofFn y) = φ.eval y) ∧ o < n + C.size ∧
      (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < n → w ≠ x.val) ∧
        (n ≤ w → ∀ g ∈ C.gates[w - n]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧
      (∀ y : Fin n → Bool, (C.wires (List.ofFn y)).getD o false =
        φ.eval (Function.update y x false)) := by
  let st := walk x φ
  let f := flush n st
  obtain ⟨hsOK, hsCost, hsFlag, hsVal⟩ := walk_spec φ x (hro x)
  change st.OK n at hsOK
  change st.gs.length + (φ.path x).length + 1 = φ.leaves.length + (aRun (φ.path x)).1 at hsCost
  change flags st = (aRun (φ.path x)).2 at hsFlag
  change ∀ y : Fin n → Bool, φ.eval y = st.full x y ∧
    φ.eval (Function.update y x false) = st.low y at hsVal
  obtain ⟨u, hu, hfOK, huLen, hfFlag, hfVal⟩ := flush_spec st hsOK
  change f.gs = st.gs ++ u at hu
  change f.OK n at hfOK
  change flags f = (aFlush (flags st)).2 at hfFlag
  change ∀ y : Fin n → Bool, f.R y = st.low y ∧
    f.Av y = (st.Av y && st.Pv y) ∧ f.Pv y = true at hfVal
  have hClean : f.clear x := flush_clear st x (walk_clear φ x (hro x))
  have hSome : f.rho ≠ none := by
    intro he
    obtain ⟨y, z, hyz⟩ := hlo
    apply hyz
    rw [(hsVal y).2, (hsVal z).2, ← (hfVal y).1, ← (hfVal z).1]
    simp [St.R, he]
  obtain ⟨o, hoEq⟩ : ∃ o, f.rho = some o := by
    cases he : f.rho with
    | none => exact (hSome he).elim
    | some o => exact ⟨o, rfl⟩
  have ho : o < n + f.gs.length := by
    have h := hfOK.2.1
    rwa [hoEq] at h
  have hoNe : o ≠ x.val := by
    intro he
    exact hClean.2.1 (he ▸ hoEq)
  let C := finish x f
  obtain ⟨t, ht, hMono, htLen, hEval⟩ := finish_spec x f hfOK
  change C.gates = f.gs ++ t at ht
  have hR : f.rho.isSome = st.rho.isSome := by
    change (flags f).1 = (flags st).1
    rw [hfFlag]
    exact (flush_flag_effect (flags st)).1
  have hA : f.A.isSome = (st.A.isSome || st.P.isSome) := by
    change (flags f).2.1 = ((flags st).2.1 || (flags st).2.2)
    rw [hfFlag]
    exact (flush_flag_effect (flags st)).2
  have hCost : C.size = st.gs.length + lastCost (flags st) := by
    change C.gates.length = _
    rw [ht, hu, List.length_append, List.length_append, htLen, huLen, hR, hA]
    simp [lastCost, flags, Nat.add_assoc]
  have hCount := (run_count (φ.path x)).2
  rw [← hsFlag] at hCount
  rw [leaves_card φ hro] at hsCost
  have hAbove : andAbove φ x = trans (φ.path x) := merge_drop_count _
  refine ⟨C, o, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    have hg' := hMono g hg
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hg'
  · have hn := x.isLt
    omega
  · intro y
    change (finish x f).eval (List.ofFn y) = _
    rw [hEval y, (hfVal y).1, (hfVal y).2.1, (hsVal y).1]
    simp [St.full, Bool.and_assoc]
  · change o < n + C.gates.length
    rw [ht, List.length_append]
    omega
  · rw [ht]
    exact prefix_cone x f.gs t C.output o hClean.1 ho hoNe
  · intro y
    change val y C.gates o = _
    rw [ht, val_append_lt y _ t o ho, (hsVal y).2, ← (hfVal y).1]
    simp [St.R, hoEq]

end PEqualNP.Outside.L_meta_98938_aux

theorem PEqualNP.Outside.L_meta_98938 :
    ∀ (n : ℕ) (φ : PEqualNP.ReadOnceFormula.Formula n) (x : Fin n),
      PEqualNP.ReadOnceFormula.ReadOnce φ →
      PEqualNP.ReadOnceFormula.Depends φ x →
      PEqualNP.ReadOnceFormula.LowNonconst φ x →
      ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ),
        PEqualNP.MetaComplexity.Monotone2 C ∧
        C.size ≤ n - 1 + PEqualNP.ReadOnceFormula.andAbove φ x ∧
        (∀ y : Fin n → Bool, C.eval (List.ofFn y) = φ.eval y) ∧
        o < n + C.size ∧
        (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < n → w ≠ x.val) ∧
          (n ≤ w → ∀ g ∈ C.gates[w - n]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧
        (∀ y : Fin n → Bool, (C.wires (List.ofFn y)).getD o false =
          φ.eval (Function.update y x false)) := by
  intro n φ x hro _ hlow
  exact PEqualNP.Outside.L_meta_98938_aux.solve φ x hro hlow

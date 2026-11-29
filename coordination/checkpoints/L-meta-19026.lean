import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.R_meta_19026_2
import PEqualNP.Outside.L_meta_17597
import PEqualNP.Outside.L_meta_5869
import PEqualNP.Outside.L_meta_19006

namespace PEqualNP.Outside.L_meta_19026_clean

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

lemma wiresFrom_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    wiresFrom (gs₁ ++ gs₂) w = wiresFrom gs₂ (wiresFrom gs₁ w) := by
  simp [wiresFrom, List.foldl_append]

lemma wiresFrom_ext (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    let v := g.op.eval (g.inputs.map fun i => w.getD i false)
    obtain ⟨t, ht, hl⟩ := ih (w ++ [v])
    refine ⟨v :: t, ?_, by simp [hl]⟩
    have hstep : wiresFrom (g :: gs) w = wiresFrom gs (w ++ [v]) := rfl
    rw [hstep, ht]
    simp

lemma length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_ext gs w
  rw [ht, List.length_append, hl]

lemma getD_wiresFrom_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_ext gs w
  rw [ht, List.getD_append _ _ _ _ h]

lemma getD_wiresFrom_take (gs : List Gate) (w : List Bool) (k i : ℕ) (hk : k ≤ gs.length) :
    (wiresFrom (gs.take k) w).getD i false =
      if i < w.length + k then (wiresFrom gs w).getD i false else false := by
  have hlen : (wiresFrom (gs.take k) w).length = w.length + k := by
    rw [length_wiresFrom, List.length_take, min_eq_left hk]
  split_ifs with hi
  · have hsplit : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
    conv_rhs => rw [hsplit, wiresFrom_append]
    exact (getD_wiresFrom_lt (gs.drop k) (wiresFrom (gs.take k) w) i (by omega)).symm
  · rw [List.getD_eq_default]
    omega

lemma getD_snoc_eq (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp

lemma getD_wiresFrom_gate (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k < gs.length) :
    (wiresFrom gs w).getD (w.length + k) false =
      (gs[k]).op.eval ((gs[k]).inputs.map fun i =>
        if i < w.length + k then (wiresFrom gs w).getD i false else false) := by
  have hsplit : gs = gs.take k ++ gs[k] :: gs.drop (k + 1) := by
    have h1 := (List.take_append_drop k gs).symm
    rw [List.drop_eq_getElem_cons hk] at h1
    exact h1
  have hlen : (wiresFrom (gs.take k) w).length = w.length + k := by
    rw [length_wiresFrom, List.length_take, min_eq_left (Nat.le_of_lt hk)]
  have heq : wiresFrom gs w =
      wiresFrom (gs.drop (k + 1))
        (wiresFrom (gs.take k) w ++
          [(gs[k]).op.eval ((gs[k]).inputs.map fun i => (wiresFrom (gs.take k) w).getD i false)]) := by
    conv_lhs => rw [hsplit, wiresFrom_append]
    rfl
  rw [heq, getD_wiresFrom_lt]
  · conv_lhs => rw [← hlen, getD_snoc_eq]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [getD_wiresFrom_take gs w k i (Nat.le_of_lt hk), heq]
  · rw [List.length_append, hlen]; simp

lemma gateOp_eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (l₁ l₂ : List Bool) (hlen : l₁.length = l₂.length)
    (hle : ∀ i, l₁.getD i false = true → l₂.getD i false = true) :
    op.eval l₁ = true → op.eval l₂ = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, id_eq]
    intro h b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have h1 : l₁.getD i false = true := by
      have hi1 : i < l₁.length := by omega
      rw [List.getD_eq_getElem _ _ hi1]
      exact h _ (List.getElem_mem hi1)
    have h2 := hle i h1
    rwa [List.getD_eq_getElem _ _ hi] at h2
  · simp only [GateOp.eval, List.any_eq_true, id_eq]
    rintro ⟨b, hb, rfl⟩
    obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem hb
    have h1 : l₁.getD i false = true := by
      rw [List.getD_eq_getElem _ _ hi]; exact hbi
    have h2 := hle i h1
    have hi2 : i < l₂.length := by omega
    rw [List.getD_eq_getElem _ _ hi2] at h2
    exact ⟨l₂[i], List.getElem_mem hi2, h2⟩

lemma wiresFrom_mono (gs : List Gate)
    (hmono : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ (w₁ w₂ : List Bool), w₁.length = w₂.length →
      (∀ i, w₁.getD i false = true → w₂.getD i false = true) →
      ∀ i, (wiresFrom gs w₁).getD i false = true → (wiresFrom gs w₂).getD i false = true := by
  induction gs with
  | nil =>
    intro w₁ w₂ _ hle i hi
    exact hle i hi
  | cons g gs ih =>
    intro w₁ w₂ hlen hle i hi
    have hstep1 : wiresFrom (g :: gs) w₁ =
        wiresFrom gs (w₁ ++ [g.op.eval (g.inputs.map fun j => w₁.getD j false)]) := rfl
    have hstep2 : wiresFrom (g :: gs) w₂ =
        wiresFrom gs (w₂ ++ [g.op.eval (g.inputs.map fun j => w₂.getD j false)]) := rfl
    rw [hstep1] at hi
    rw [hstep2]
    apply ih (fun g' hg' => hmono g' (List.mem_cons_of_mem g hg')) _ _ (by simp [hlen]) _ i hi
    intro j hj
    by_cases hlt : j < w₁.length
    · rw [List.getD_append _ _ _ _ hlt] at hj
      rw [List.getD_append _ _ _ _ (by omega)]
      exact hle j hj
    · by_cases heq : j = w₁.length
      · subst heq
        rw [getD_snoc_eq] at hj
        rw [hlen, getD_snoc_eq]
        exact gateOp_eval_mono g.op (hmono g List.mem_cons_self)
          (g.inputs.map fun k => w₁.getD k false) (g.inputs.map fun k => w₂.getD k false)
          (by simp) (by
            intro t ht
            by_cases ht_lt : t < g.inputs.length
            · rw [List.getD_eq_getElem _ _ (by simpa using ht_lt)] at ht
              rw [List.getD_eq_getElem _ _ (by simpa using ht_lt)]
              simp only [List.getElem_map] at ht ⊢
              exact hle _ ht
            · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt ht_lt)] at ht
              exact Bool.noConfusion ht) hj
      · rw [List.getD_eq_default _ _ (by simp; omega)] at hj
        exact Bool.noConfusion hj


def posRead {n : ℕ} (gs : List Gate) (w : ℕ) (x : Fin n → Bool) : Bool :=
  match w with
  | 0 => false
  | i + 1 => (wiresFrom gs (List.ofFn x)).getD i false

def clampWire (lim i : ℕ) : ℕ := if i < lim then i + 1 else 0

def gateAtPos (n : ℕ) (gs : List Gate) (w : ℕ) : Gate :=
  gs.getD (w - (n + 1)) ⟨GateOp.or, []⟩

def firstWire (n : ℕ) (gs : List Gate) (w : ℕ) : ℕ :=
  clampWire (w-1) ((gateAtPos n gs w).inputs.getD 0 (w-1))

def secondWire (n : ℕ) (gs : List Gate) (w : ℕ) : ℕ :=
  clampWire (w-1) ((gateAtPos n gs w).inputs.getD 1 ((gateAtPos n gs w).inputs.getD 0 (w-1)))

def andPos (n : ℕ) (gs : List Gate) (w : ℕ) : Bool :=
  match (gateAtPos n gs w).op with
  | GateOp.and => true
  | _ => false

lemma clamp_lt (w i : ℕ) (hw : 0 < w) : clampWire (w-1) i < w := by
  unfold clampWire
  split <;> omega

lemma pos_clamp {n : ℕ} (gs : List Gate) (lim i : ℕ) (x : Fin n → Bool) :
    posRead gs (clampWire lim i) x =
    (if i < lim then (wiresFrom gs (List.ofFn x)).getD i false else false) := by
  simp only [clampWire]
  split <;> rfl

lemma pos_input {n : ℕ} (gs : List Gate) (i : ℕ) (hi : i < n) (x : Fin n → Bool) :
    posRead gs (i+1) x = x ⟨i,hi⟩ := by
  change (wiresFrom gs (List.ofFn x)).getD i false = x ⟨i,hi⟩
  rw [getD_wiresFrom_lt _ _ _ (by simpa using hi)]
  rw [List.getD_eq_getElem (List.ofFn x) false (by simpa using hi),List.getElem_ofFn]

lemma pos_mono {n : ℕ} (gs : List Gate)
    (ops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (w : ℕ) (x y : Fin n → Bool) (le : ∀ i, x i = true → y i = true) :
    posRead gs w x = true → posRead gs w y = true := by
  cases w with
  | zero => simp [posRead]
  | succ i =>
    apply wiresFrom_mono gs ops _ _ (by simp)
    intro j h
    by_cases hj : j < n
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn] at h ⊢
      exact le _ h
    · rw [List.getD_eq_default _ _ (by simp; omega)] at h
      contradiction

def edgeTrue {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Bool) : Prop :=
  ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true

def singletonBits {n : ℕ} (u : Fin n) : Fin n → Bool := fun z => decide (z = u)
def pairBits {n : ℕ} (u v : Fin n) : Fin n → Bool := fun z => decide (z = u ∨ z = v)

lemma edge_single {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    ¬ edgeTrue G (singletonBits u) := by
  rintro ⟨i,j,h,hi,hj⟩
  simp only [singletonBits, decide_eq_true_eq] at hi hj
  subst i
  subst j
  exact G.loopless.irrefl u h

lemma edge_pair {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    edgeTrue G (pairBits u v) ↔ G.Adj u v := by
  constructor
  · rintro ⟨i,j,h,hi,hj⟩
    simp only [pairBits, decide_eq_true_eq] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (G.loopless.irrefl _ h).elim
    · exact h
    · exact h.symm
    · exact (G.loopless.irrefl _ h).elim
  · intro h
    exact ⟨u,v,h,by simp [pairBits],by simp [pairBits]⟩

lemma binary_eval (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (l : List ℕ) (hl : l.length ≤ 2) (nonempty : op = GateOp.and → l ≠ [])
    (v : ℕ → Bool) (lim : ℕ) (vd : v lim = false) :
    op.eval (l.map v) =
      (if (match op with | GateOp.and => true | _ => false) then
        v (l.getD 0 lim) && v (l.getD 1 (l.getD 0 lim))
       else v (l.getD 0 lim) || v (l.getD 1 (l.getD 0 lim))) := by
  cases l with
  | nil =>
    rcases hop with rfl | rfl
    · exact (nonempty rfl rfl).elim
    · simp [GateOp.eval,vd]
  | cons i t =>
    cases t with
    | nil => rcases hop with rfl | rfl <;> simp [GateOp.eval]
    | cons j t =>
      have ht : t = [] := List.length_eq_zero_iff.mp (by simpa using hl)
      subst t
      rcases hop with rfl | rfl <;> simp [GateOp.eval]

def supports {n : ℕ} (gs : List Gate) (w : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u => posRead gs w (singletonBits u) = true

lemma mem_support {n : ℕ} (gs : List Gate) (w : ℕ) (u : Fin n) :
    u ∈ supports gs w ↔ posRead gs w (singletonBits u) = true := by simp [supports]


def cleanOn {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate) : Prop :=
  ∀ (j : Fin gs.length) (x : Fin n → Bool),
    (x = (fun _ => false) ∨ (∃ u, x = singletonBits u) ∨ (∃ u v, x = pairBits u v)) →
    (gs.get j).op = GateOp.and →
    (wiresFrom gs (List.ofFn x)).getD (n + j.val) false = true → edgeTrue G x

def binaryOps (gs : List Gate) : Prop :=
  ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

lemma gateAt_index {n : ℕ} (gs : List Gate) (j : ℕ) (hj : j < gs.length) :
    gateAtPos n gs (n+j+1) = gs[j] := by
  unfold gateAtPos
  rw [show n+j+1-(n+1) = j by omega,List.getD_eq_getElem _ _ hj]

lemma pos_gate {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate)
    (ops : binaryOps gs) (clean : cleanOn G gs)
    (w : ℕ) (lo : n+1 ≤ w) (hi : w < n+1+gs.length) (x : Fin n → Bool) :
    posRead gs w x =
      (if andPos n gs w then
        posRead gs (firstWire n gs w) x && posRead gs (secondWire n gs w) x
       else posRead gs (firstWire n gs w) x || posRead gs (secondWire n gs w) x) := by
  let j := w-(n+1)
  have hj : j < gs.length := by dsimp [j]; omega
  have hw : w = n+j+1 := by dsimp [j]; omega
  have hg := ops _ (List.getElem_mem hj)
  have nonempty : gs[j].op = GateOp.and → gs[j].inputs ≠ [] := by
    intro ha hempty
    let z : Fin n → Bool := fun _ => false
    have eqg := getD_wiresFrom_gate gs (List.ofFn z) j hj
    simp only [List.length_ofFn, hempty, List.map_nil, ha, GateOp.eval, List.all_nil] at eqg
    obtain ⟨u,v,_,h,_⟩ := clean ⟨j,hj⟩ z (Or.inl rfl) ha eqg
    contradiction
  rw [hw]
  simp only [firstWire, secondWire, andPos, gateAt_index gs j hj, Nat.add_sub_cancel, pos_clamp]
  change (wiresFrom gs (List.ofFn x)).getD (n+j) false = _
  have h := getD_wiresFrom_gate gs (List.ofFn x) j hj
  simp only [List.length_ofFn] at h
  rw [h]
  exact binary_eval gs[j].op hg.1 gs[j].inputs hg.2 nonempty
    (fun i => if i < n+j then (wiresFrom gs (List.ofFn x)).getD i false else false)
    (n+j) (by simp)

lemma pos_clean {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate)
    (clean : cleanOn G gs) (w : ℕ) (lo : n+1 ≤ w) (hi : w < n+1+gs.length)
    (ha : andPos n gs w = true) (x : Fin n → Bool)
    (hx : x = (fun _ => false) ∨ (∃ u, x = singletonBits u) ∨ (∃ u v, x = pairBits u v)) :
    posRead gs w x = true → edgeTrue G x := by
  let j := w-(n+1)
  have hj : j < gs.length := by dsimp [j]; omega
  have hw : w = n+j+1 := by dsimp [j]; omega
  rw [hw] at ha ⊢
  simp only [andPos, gateAt_index gs j hj] at ha
  have hop : gs[j].op = GateOp.and := by
    cases h : gs[j].op <;> simp_all
  exact clean ⟨j,hj⟩ x hx hop

lemma support_base {n : ℕ} (gs : List Gate) (w : ℕ) (hw : w < n+1) :
    (supports (n:=n) gs w).card ≤ 1 := by
  cases w with
  | zero => simp [supports,posRead]
  | succ i =>
    have hi : i < n := by omega
    have hs : supports gs (i+1) = {⟨i,hi⟩} := by
      ext u
      simp [mem_support,pos_input gs i hi,singletonBits,eq_comm]
    simp [hs]

lemma hit_base {n : ℕ} (gs : List Gate) (w : ℕ) (u v : Fin n) (hw : w < n+1) :
    posRead gs w (pairBits u v) = true → u ∈ supports gs w ∨ v ∈ supports gs w := by
  cases w with
  | zero => simp [posRead]
  | succ i =>
    have hi : i<n := by omega
    simp [mem_support,pos_input gs i hi,pairBits,singletonBits]

lemma support_and {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate)
    (clean : cleanOn G gs) (w : ℕ) (lo : n+1 ≤ w) (hi : w < n+1+gs.length)
    (ha : andPos n gs w = true) : supports (n:=n) gs w = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  exact edge_single G u (pos_clean G gs clean w lo hi ha _ (Or.inr (Or.inl ⟨u, rfl⟩)) ((mem_support gs w u).mp hu))

lemma support_or {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate)
    (ops : binaryOps gs) (clean : cleanOn G gs) (w : ℕ) (lo : n+1 ≤ w)
    (hi : w < n+1+gs.length) (ha : andPos n gs w = false) :
    supports (n:=n) gs w = supports gs (firstWire n gs w) ∪ supports gs (secondWire n gs w) := by
  ext u
  simp only [Finset.mem_union,mem_support,pos_gate G gs ops clean w lo hi,ha]
  simp

lemma cross_support {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate)
    (ops : binaryOps gs) (clean : cleanOn G gs) (w : ℕ) (lo : n+1 ≤ w)
    (hi : w < n+1+gs.length) (ha : andPos n gs w = true)
    (u : Fin n) (hu : u ∈ supports gs (firstWire n gs w))
    (v : Fin n) (hv : v ∈ supports gs (secondWire n gs w)) : G.Adj u v := by
  apply (edge_pair G u v).mp
  apply pos_clean G gs clean w lo hi ha _ (Or.inr (Or.inr ⟨u, v, rfl⟩))
  rw [pos_gate G gs ops clean w lo hi,ha]
  simp only [ite_true, Bool.and_eq_true]
  have hm := pos_mono (n:=n) gs (fun g h => (ops g h).1)
  constructor
  · apply hm (firstWire n gs w) (singletonBits u) (pairBits u v) _ ((mem_support _ _ _).mp hu)
    intro i ht
    simp only [singletonBits,decide_eq_true_eq] at ht
    simp [pairBits,ht]
  · apply hm (secondWire n gs w) (singletonBits v) (pairBits u v) _ ((mem_support _ _ _).mp hv)
    intro i ht
    simp only [singletonBits,decide_eq_true_eq] at ht
    simp [pairBits,ht]


lemma root_read {n : ℕ} (gs : List Gate) (out : ℕ) (x : Fin n → Bool) :
    posRead gs (clampWire (n+gs.length) out) x = (Circuit.mk gs out).eval (List.ofFn x) := by
  rw [pos_clamp]
  change (if out < n+gs.length then _ else _) = (wiresFrom gs (List.ofFn x)).getD out false
  split_ifs with h
  · rfl
  · symm
    apply List.getD_eq_default
    simpa only [length_wiresFrom, List.length_ofFn] using Nat.le_of_not_lt h

lemma root_bound (n len out : ℕ) : clampWire (n+len) out < n+1+len := by
  unfold clampWire
  split <;> omega

lemma root_support_empty {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate) (out : ℕ)
    (heval : ∀ x, (Circuit.mk gs out).eval (List.ofFn x) = true ↔ edgeTrue G x) :
    supports (n:=n) gs (clampWire (n+gs.length) out) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u h
  apply edge_single G u
  apply (heval _).mp
  rw [← root_read]
  exact (mem_support _ _ _).mp h

lemma root_hits {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate) (out : ℕ)
    (heval : ∀ x, (Circuit.mk gs out).eval (List.ofFn x) = true ↔ edgeTrue G x) :
    ∀ u v, G.Adj u v → posRead gs (clampWire (n+gs.length) out) (pairBits u v) = true := by
  intro u v h
  rw [root_read,heval]
  exact (edge_pair G u v).mpr h

theorem countUnion {α : Type*} [DecidableEq α] (support : ℕ → Finset α)
    (paid : Finset ℕ) (m : ℕ)
    (step : ∀ w < m, 1 < (support w).card → ∃ cs : Finset ℕ,
      cs ⊆ Finset.range w ∧ support w ⊆ cs.biUnion support ∧
      cs.card ≤ 1 + (if w ∈ paid then 1 else 0))
    (roots : Finset ℕ) (hr : roots ⊆ Finset.range m) :
    (roots.biUnion support).card ≤ roots.card + ((Finset.range m) ∩ paid).card := by
  classical
  induction m generalizing roots with
  | zero =>
    have : roots = ∅ := by simpa using hr
    simp [this]
  | succ m ih =>
    have old := ih (fun w hw => step w (by omega))
    have hpre : roots.erase m ⊆ Finset.range m := by
      intro w hw
      have ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
      have hlt := Finset.mem_range.mp (hr hmem)
      exact Finset.mem_range.mpr (by omega)
    have hcost : ((Finset.range (m + 1)) ∩ paid).card =
        ((Finset.range m) ∩ paid).card + (if m ∈ paid then 1 else 0) := by
      by_cases h : m ∈ paid
      · have he : Finset.range (m + 1) ∩ paid = insert m (Finset.range m ∩ paid) := by
          ext w
          by_cases hw : w = m <;> simp [Finset.range_add_one, hw, h]
        simp [he, h]
      · have he : Finset.range (m + 1) ∩ paid = Finset.range m ∩ paid := by
          ext w
          by_cases hw : w = m <;> simp [Finset.range_add_one, hw, h]
        simp [he, h]
    rw [hcost]
    by_cases hm : m ∈ roots
    · have hrins := Finset.insert_erase hm
      have hroots : (roots.erase m).card + 1 = roots.card :=
        Finset.card_erase_add_one hm
      by_cases hb : 1 < (support m).card
      · obtain ⟨cs, hcpre, hcov, hcard⟩ := step m (by omega) hb
        have hsub : roots.biUnion support ⊆ ((roots.erase m) ∪ cs).biUnion support := by
          intro a ha
          obtain ⟨w, hw, haw⟩ := Finset.mem_biUnion.mp ha
          by_cases heq : w = m
          · subst w
            obtain ⟨v, hv, hav⟩ := Finset.mem_biUnion.mp (hcov haw)
            exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_union_right _ hv, hav⟩
          · exact Finset.mem_biUnion.mpr
              ⟨w, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨heq, hw⟩), haw⟩
        have hh := old ((roots.erase m) ∪ cs) (Finset.union_subset hpre hcpre)
        have hh' := Finset.card_le_card hsub
        have hu := Finset.card_union_le (roots.erase m) cs
        omega
      · have hh := old (roots.erase m) hpre
        have he : roots.biUnion support = support m ∪ (roots.erase m).biUnion support := by
          conv_lhs => rw [← hrins]
          rw [Finset.biUnion_insert]
        rw [he]
        have hu := Finset.card_union_le (support m) ((roots.erase m).biUnion support)
        omega
    · rw [Finset.erase_eq_of_notMem hm] at hpre
      have hh := old roots hpre
      omega

theorem dag_union_bound {α : Type*} [DecidableEq α] (f : ℕ → Finset α) (R B : Finset ℕ)
    (step : ∀ i, 1 < (f i).card → (∃ a < i, f i ⊆ f a) ∨
      (i ∈ B ∧ ∃ a < i, ∃ b < i, f i ⊆ f a ∪ f b)) :
    (R.biUnion f).card ≤ R.card + B.card := by
  classical
  let m := R.sup id + 1
  have hr : R ⊆ Finset.range m := by
    intro w hw
    have h : w ≤ R.sup id := Finset.le_sup (f := id) hw
    exact Finset.mem_range.mpr (by dsimp [m]; omega)
  have haux : (R.biUnion f).card ≤ R.card + (Finset.range m ∩ B).card := by
    apply countUnion f B m _ R hr
    intro i _ hi
    rcases step i hi with ⟨a, ha, hsub⟩ | ⟨hiB, a, ha, b, hb, hsub⟩
    · refine ⟨{a}, ?_, ?_, ?_⟩
      · simpa using ha
      · simpa using hsub
      · simp
    · refine ⟨{a,b}, ?_, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Finset.mem_range.mpr ha
        · rw [Finset.mem_singleton.mp hw]
          exact Finset.mem_range.mpr hb
      · simpa using hsub
      · simp only [hiB, ite_true]
        exact Finset.card_le_two
  have hl := Finset.card_le_card (Finset.inter_subset_right (s₁ := Finset.range m) (s₂ := B))
  omega

theorem gate_partition_count (n len : ℕ) (A : ℕ → Bool) (S : ℕ → Finset (Fin n)) :
    ((Finset.range (n + 1 + len)).filter (fun w => n + 1 ≤ w ∧ A w = true)).card +
    ((Finset.range (n + 1 + len)).filter (fun w => n + 1 ≤ w ∧ A w = false ∧
      1 < (S w).card)).card +
    ((Finset.range (n + 1 + len)).filter (fun w => n + 1 ≤ w ∧ A w = false ∧
      (S w).card ≤ 1)).card ≤ len := by
  classical
  let gates := Finset.range (n + 1 + len)
  let ands := gates.filter (fun w => n + 1 ≤ w ∧ A w = true)
  let large := gates.filter (fun w => n + 1 ≤ w ∧ A w = false ∧ 1 < (S w).card)
  let small := gates.filter (fun w => n + 1 ≤ w ∧ A w = false ∧ (S w).card ≤ 1)
  change ands.card + large.card + small.card ≤ len
  have hdis : Disjoint ands large := by
    apply Finset.disjoint_left.mpr
    intro w h₁ h₂
    have a := (Finset.mem_filter.mp h₁).2.2
    have b := (Finset.mem_filter.mp h₂).2.2.1
    simp_all
  have hdis' : Disjoint (ands ∪ large) small := by
    apply Finset.disjoint_left.mpr
    intro w h₁ h₂
    have b := (Finset.mem_filter.mp h₂).2.2
    rcases Finset.mem_union.mp h₁ with ha | hl
    · have a := (Finset.mem_filter.mp ha).2.2
      simp_all
    · have a := (Finset.mem_filter.mp hl).2.2.2
      exact (Nat.not_lt_of_ge b.2) a
  have hsub : (ands ∪ large) ∪ small ⊆ Finset.Ico (n+1) (n+1+len) := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · rcases Finset.mem_union.mp h with h | h <;>
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp h).2.1,
          Finset.mem_range.mp (Finset.mem_filter.mp h).1⟩
    · exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp h).2.1,
        Finset.mem_range.mp (Finset.mem_filter.mp h).1⟩
  rw [← Finset.card_union_of_disjoint hdis, ← Finset.card_union_of_disjoint hdis']
  simpa using Finset.card_le_card hsub

def coverCert {n : ℕ} (k N : ℕ) (S : ℕ → Finset (Fin n))
    (a b : ℕ → ℕ) (A : ℕ → Bool)
    (ha : ∀ w, k ≤ w → w < N → a w < w)
    (hb : ∀ w, k ≤ w → w < N → b w < w) (w : ℕ) : Finset (Fin n) :=
  if (S w).card ≤ 1 then
    if _hg : k ≤ w ∧ w < N then
      if A w = true then
        if (S (a w)).card ≤ 1 then coverCert k N S a b A ha hb (a w)
        else coverCert k N S a b A ha hb (b w)
      else
        coverCert k N S a b A ha hb (a w) ∪ coverCert k N S a b A ha hb (b w)
    else S w
  else ∅
termination_by w
decreasing_by all_goals first | exact ha _ _hg.1 _hg.2 | exact hb _ _hg.1 _hg.2

theorem cover_half (n k N r : ℕ) (G : SimpleGraph (Fin n))
    (S : ℕ → Finset (Fin n)) (H : ℕ → Fin n → Fin n → Prop)
    (a b : ℕ → ℕ) (A : ℕ → Bool) (hr : r < N) (hrS : S r = ∅)
    (hrH : ∀ u v, G.Adj u v → H r u v)
    (hinput : ∀ w u v, w < k → H w u v → u ∈ S w ∨ v ∈ S w)
    (ha : ∀ w, k ≤ w → w < N → a w < w)
    (hb : ∀ w, k ≤ w → w < N → b w < w)
    (horS : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (horH : ∀ w u v, k ≤ w → w < N → A w = false → H w u v →
      H (a w) u v ∨ H (b w) u v)
    (handS : ∀ w, k ≤ w → w < N → A w = true →
      (S (a w)).card ≤ 1 ∨ (S (b w)).card ≤ 1)
    (handH : ∀ w u v, k ≤ w → w < N → A w = true → H w u v →
      H (a w) u v ∧ H (b w) u v)
    (hdag : ∀ (f : ℕ → Finset (Fin n)) (R B : Finset ℕ),
      (∀ i, 1 < (f i).card → (∃ a < i, f i ⊆ f a) ∨
        (i ∈ B ∧ ∃ a < i, ∃ b < i, f i ⊆ f a ∪ f b)) →
      (R.biUnion f).card ≤ R.card + B.card) :
    ∃ T : Finset (Fin n), (∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T) ∧
      T.card ≤ 1 + ((Finset.range N).filter fun w =>
        k ≤ w ∧ A w = false ∧ (S w).card ≤ 1).card := by
  let f := coverCert k N S a b A ha hb
  let B := (Finset.range N).filter fun w => k ≤ w ∧ A w = false ∧ (S w).card ≤ 1
  have feq (w : ℕ) : f w =
      if (S w).card ≤ 1 then
        if k ≤ w ∧ w < N then
          if A w = true then
            if (S (a w)).card ≤ 1 then f (a w) else f (b w)
          else f (a w) ∪ f (b w)
        else S w
      else ∅ := by
    exact coverCert.eq_1 ..
  have hit : ∀ w, w < N → (S w).card ≤ 1 →
      ∀ u v, H w u v → u ∈ f w ∨ v ∈ f w := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw ht u v hwuv
      rw [feq, ite_eq_left ht]
      by_cases hkw : k ≤ w
      · rw [ite_eq_left ⟨hkw, hw⟩]
        cases hg : A w with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have heq := horS w hkw hw hg
          have hta : (S (a w)).card ≤ 1 := by
            apply (Finset.card_le_card _).trans ht
            rw [heq]
            exact Finset.subset_union_left
          have htb : (S (b w)).card ≤ 1 := by
            apply (Finset.card_le_card _).trans ht
            rw [heq]
            exact Finset.subset_union_right
          have hia := ha w hkw hw
          have hib := hb w hkw hw
          rcases horH w u v hkw hw hg hwuv with h | h
          · have hitA := ih _ hia (hia.trans hw) hta u v h
            simp only [Finset.mem_union]
            tauto
          · have hitB := ih _ hib (hib.trans hw) htb u v h
            simp only [Finset.mem_union]
            tauto
        | true =>
          simp only [ite_true]
          have hz := handH w u v hkw hw hg hwuv
          by_cases htA : (S (a w)).card ≤ 1
          · rw [ite_eq_left htA]
            have hl := ha w hkw hw
            exact ih _ hl (hl.trans hw) htA u v hz.1
          · rw [ite_eq_right htA]
            have hl := hb w hkw hw
            exact ih _ hl (hl.trans hw) ((handS w hkw hw hg).resolve_left htA) u v hz.2
      · rw [ite_eq_right (fun h => hkw h.1)]
        exact hinput w u v (Nat.lt_of_not_ge hkw) hwuv
  refine ⟨f r, fun u v huv => hit r hr (by simp [hrS]) u v (hrH u v huv), ?_⟩
  have hstep (w : ℕ) (hw : 1 < (f w).card) :
      (∃ j < w, f w ⊆ f j) ∨
        (w ∈ B ∧ ∃ i < w, ∃ j < w, f w ⊆ f i ∪ f j) := by
    have ht : (S w).card ≤ 1 := by
      by_contra ht
      rw [feq, ite_eq_right ht] at hw
      simp at hw
    have hg : k ≤ w ∧ w < N := by
      by_contra h
      rw [feq, ite_eq_left ht, ite_eq_right h] at hw
      omega
    have hia := ha w hg.1 hg.2
    have hib := hb w hg.1 hg.2
    cases hop : A w with
    | false =>
      right
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg.2, hg.1, hop, ht⟩,
        a w, hia, b w, hib, ?_⟩
      rw [feq, ite_eq_left ht, ite_eq_left hg, hop]
      simp
    | true =>
      left
      by_cases htA : (S (a w)).card ≤ 1
      · refine ⟨a w, hia, ?_⟩
        rw [feq, ite_eq_left ht, ite_eq_left hg, ite_eq_left hop, ite_eq_left htA]
      · refine ⟨b w, hib, ?_⟩
        rw [feq, ite_eq_left ht, ite_eq_left hg, ite_eq_left hop, ite_eq_right htA]
  simpa [B] using hdag f {r} B hstep

theorem edge_birth (n k N r : ℕ) (S : ℕ → Finset (Fin n))
    (H : ℕ → Fin n → Fin n → Prop) (a b : ℕ → ℕ) (A : ℕ → Bool)
    (x y : Fin n) (hr : r < N) (hxy : H r x y) (hx : x ∉ S r) (hy : y ∉ S r)
    (hinput : ∀ w u v, w < k → H w u v → u ∈ S w ∨ v ∈ S w)
    (ha : ∀ w, k ≤ w → w < N → a w < w)
    (hb : ∀ w, k ≤ w → w < N → b w < w)
    (horS : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (horH : ∀ w u v, k ≤ w → w < N → A w = false → H w u v →
      H (a w) u v ∨ H (b w) u v)
    (handH : ∀ w u v, k ≤ w → w < N → A w = true → H w u v →
      H (a w) u v ∧ H (b w) u v)
    (hdisj : ∀ w, k ≤ w → w < N → A w = true → Disjoint (S (a w)) (S (b w))) :
    ∃ w, k ≤ w ∧ w < N ∧ A w = true ∧
      ((x ∈ S (a w) ∧ y ∈ S (b w)) ∨ (y ∈ S (a w) ∧ x ∈ S (b w))) := by
  induction r using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hkw : k ≤ w
    · have hia := ha w hkw hr
      have hib := hb w hkw hr
      cases hop : A w with
      | false =>
        have hSw := horS w hkw hr hop
        rw [hSw, Finset.mem_union] at hx hy
        rcases horH w x y hkw hr hop hxy with h | h
        · exact ih _ hia (hia.trans hr) h (fun h => hx (.inl h)) (fun h => hy (.inl h))
        · exact ih _ hib (hib.trans hr) h (fun h => hx (.inr h)) (fun h => hy (.inr h))
      | true =>
        have htrue := handH w x y hkw hr hop hxy
        by_cases hsa : x ∈ S (a w) ∨ y ∈ S (a w)
        · by_cases hsb : x ∈ S (b w) ∨ y ∈ S (b w)
          · refine ⟨w, hkw, hr, hop, ?_⟩
            have hd := Finset.disjoint_left.mp (hdisj w hkw hr hop)
            rcases hsa with hax | hay <;> rcases hsb with hbx | hby
            · exact False.elim (hd hax hbx)
            · exact Or.inl ⟨hax, hby⟩
            · exact Or.inr ⟨hay, hbx⟩
            · exact False.elim (hd hay hby)
          · exact ih _ hib (hib.trans hr) htrue.2 (fun h => hsb (.inl h)) (fun h => hsb (.inr h))
        · exact ih _ hia (hia.trans hr) htrue.1 (fun h => hsa (.inl h)) (fun h => hsa (.inr h))
    · rcases hinput w x y (Nat.lt_of_not_ge hkw) hxy with h | h
      · exact False.elim (hx h)
      · exact False.elim (hy h)

theorem edge_finset_gate_bound (n k N : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : ℕ → Finset (Fin n)) (a b : ℕ → ℕ) (A : ℕ → Bool)
    (hc4 : ∀ a b c d : Fin n, a ≠ c → b ≠ d →
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hsmall : ∀ w < k, (S w).card ≤ 1)
    (hparents : ∀ w, k ≤ w → w < N → a w < w ∧ b w < w)
    (hzero : ∀ w, k ≤ w → w < N → A w = true → S w = ∅)
    (hunion : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (hjoin : ∀ w, k ≤ w → w < N → A w = true →
      ∀ u ∈ S (a w), ∀ v ∈ S (b w), G.Adj u v)
    (hside : ∀ w, k ≤ w → w < N → A w = true →
      (S (a w)).card ≤ 1 ∨ (S (b w)).card ≤ 1)
    (hcover : ∀ u v, G.Adj u v → ∃ w, k ≤ w ∧ w < N ∧ A w = true ∧
      ((u ∈ S (a w) ∧ v ∈ S (b w)) ∨ (v ∈ S (a w) ∧ u ∈ S (b w)))) :
    G.edgeFinset.card ≤
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = true)).card +
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ 1 < (S w).card)).card := by
  classical
  cases isEmpty_or_nonempty (Fin n) with
  | inl h =>
    have := h
    have he : G.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem (fun e => isEmptyElim e)
    simp [he]
  | inr hn =>
    let z := Classical.choice hn
    let AS := (Finset.range N).filter (fun w => k ≤ w ∧ A w = true)
    let OS := (Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ 1 < (S w).card)
    let adj (c : Fin n) (w : ℕ) := ∀ x ∈ S w, G.Adj c x
    let F (c : Fin n) (w : ℕ) := if w < N ∧ adj c w then S w else ∅
    have pick : ∀ w, ∃ (c : Fin n) (j : ℕ), w ∈ AS →
        ∀ u ∈ S (a w), ∀ v ∈ S (b w),
          (u = c ∧ v ∈ F c j) ∨ (v = c ∧ u ∈ F c j) := by
      intro w
      by_cases hw : w ∈ AS
      · obtain ⟨hN, hk, hA⟩ : w < N ∧ k ≤ w ∧ A w = true := by simpa [AS] using hw
        obtain ⟨ha,hb⟩ := hparents w hk hN
        have hJ := hjoin w hk hN hA
        rcases hside w hk hN hA with h | h
        · by_cases hne : (S (a w)).Nonempty
          · obtain ⟨c,hc⟩ := hne
            have hf : F c (b w) = S (b w) := ite_eq_left ⟨by omega, hJ c hc⟩
            exact ⟨c, b w, fun _ u hu v hv => Or.inl ⟨Finset.card_le_one.mp h u hu c hc, hf ▸ hv⟩⟩
          · exact ⟨z, 0, fun _ u hu => (hne ⟨u,hu⟩).elim⟩
        · by_cases hne : (S (b w)).Nonempty
          · obtain ⟨c,hc⟩ := hne
            have hf : F c (a w) = S (a w) := ite_eq_left ⟨by omega, fun x hx => (hJ x hx c hc).symm⟩
            exact ⟨c, a w, fun _ u hu v hv => Or.inr ⟨Finset.card_le_one.mp h v hv c hc, hf ▸ hu⟩⟩
          · exact ⟨z, 0, fun _ _ _ v hv => (hne ⟨v,hv⟩).elim⟩
      · exact ⟨z, 0, fun h => (hw h).elim⟩
    choose cOf jOf spec using pick
    let oc (w : ℕ) := if h : ∃ c, adj c w then h.choose else z
    have owner_eq (w : ℕ) (c : Fin n) (hbig : 1 < (S w).card) (h : adj c w) : oc w = c := by
      have hex : ∃ c, adj c w := ⟨c,h⟩
      have h' : adj (oc w) w := by simpa [oc, hex] using hex.choose_spec
      by_contra hne
      obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hbig
      exact hc4 (oc w) u c v hne huv ⟨h' u hu, (h u hu).symm, h v hv, (h' v hv).symm⟩
    let R (c : Fin n) := (AS.filter (fun w => cOf w = c)).image jOf
    let B (c : Fin n) := OS.filter (fun w => oc w = c)
    have hlocal (c : Fin n) : ((R c).biUnion (F c)).card ≤ (R c).card + (B c).card := by
      apply dag_union_bound
      intro i hi
      by_cases hgood : i < N ∧ adj c i
      · have hf : F c i = S i := ite_eq_left hgood
        rw [hf] at hi
        have hk : k ≤ i := by by_contra! h; have := hsmall i h; omega
        have hA : A i = false := by
          cases he : A i with
          | false => rfl
          | true => simp [hzero i hk hgood.1 he] at hi
        have ⟨ha,hb⟩ := hparents i hk hgood.1
        have hu := hunion i hk hgood.1 hA
        have hfa : F c (a i) = S (a i) := ite_eq_left ⟨by omega,
          fun x hx => hgood.2 x (hu ▸ Finset.mem_union_left _ hx)⟩
        have hfb : F c (b i) = S (b i) := ite_eq_left ⟨by omega,
          fun x hx => hgood.2 x (hu ▸ Finset.mem_union_right _ hx)⟩
        right
        refine ⟨?_, a i, ha, b i, hb, ?_⟩
        · simp [B, OS, hgood.1, hk, hA, hi, owner_eq i c hi hgood.2]
        · rw [hf,hfa,hfb,hu]
      · simp [F,hgood] at hi
    let E (c : Fin n) := ((R c).biUnion (F c)).image (fun x => s(c,x))
    have subset : G.edgeFinset ⊆ Finset.univ.biUnion E := by
      intro e
      induction e using Sym2.inductionOn with
      | _ u v =>
        intro he
        have huv : G.Adj u v := G.mem_edgeFinset.mp he
        obtain ⟨w,hk,hN,hA,how⟩ := hcover u v huv
        have hw : w ∈ AS := by simp [AS,hN,hk,hA]
        have hj : jOf w ∈ R (cOf w) := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw,rfl⟩)
        have member (t : Fin n) (ht : t ∈ F (cOf w) (jOf w)) :
            s(cOf w,t) ∈ Finset.univ.biUnion E :=
          Finset.mem_biUnion.mpr ⟨cOf w, Finset.mem_univ _,
            Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨jOf w,hj,ht⟩)⟩
        rcases how with ⟨hu,hv⟩ | ⟨hv,hu⟩
        · rcases spec w hw u hu v hv with ⟨he,ht⟩ | ⟨he,ht⟩
          · simpa only [he] using member v ht
          · simpa only [he, Sym2.eq_swap] using member u ht
        · rcases spec w hw v hv u hu with ⟨he,ht⟩ | ⟨he,ht⟩
          · simpa only [he, Sym2.eq_swap] using member u ht
          · simpa only [he] using member v ht
    have hrs : (∑ c, (AS.filter (fun w => cOf w = c)).card) = AS.card :=
      (Finset.card_eq_sum_card_fiberwise (f := cOf) (t := Finset.univ) (by simp)).symm
    have hbs : (∑ c, (B c).card) = OS.card :=
      (Finset.card_eq_sum_card_fiberwise (f := oc) (t := Finset.univ) (by simp)).symm
    calc
      G.edgeFinset.card ≤ (Finset.univ.biUnion E).card := Finset.card_le_card subset
      _ ≤ ∑ c, (E c).card := Finset.card_biUnion_le
      _ ≤ ∑ c, ((AS.filter (fun w => cOf w = c)).card + (B c).card) := by
        apply Finset.sum_le_sum
        intro c _
        exact Finset.card_image_le.trans ((hlocal c).trans (Nat.add_le_add_right Finset.card_image_le _))
      _ = _ := by rw [Finset.sum_add_distrib, hrs, hbs]

theorem total_from_model (n k N r L : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : ℕ → Finset (Fin n)) (H : ℕ → Fin n → Fin n → Prop)
    (a b : ℕ → ℕ) (A : ℕ → Bool)
    (hc4 : ∀ a b c d : Fin n, a ≠ c → b ≠ d →
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hr : r < N) (hrS : S r = ∅) (hrH : ∀ u v, G.Adj u v → H r u v)
    (hsmall : ∀ w < k, (S w).card ≤ 1)
    (hinput : ∀ w u v, w < k → H w u v → u ∈ S w ∨ v ∈ S w)
    (ha : ∀ w, k ≤ w → w < N → a w < w)
    (hb : ∀ w, k ≤ w → w < N → b w < w)
    (horS : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (horH : ∀ w u v, k ≤ w → w < N → A w = false → H w u v →
      H (a w) u v ∨ H (b w) u v)
    (handH : ∀ w u v, k ≤ w → w < N → A w = true → H w u v →
      H (a w) u v ∧ H (b w) u v)
    (hzero : ∀ w, k ≤ w → w < N → A w = true → S w = ∅)
    (hjoin : ∀ w, k ≤ w → w < N → A w = true →
      ∀ u ∈ S (a w), ∀ v ∈ S (b w), G.Adj u v)
    (hpartition :
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = true)).card +
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ 1 < (S w).card)).card +
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ (S w).card ≤ 1)).card ≤ L) :
    ∃ T : Finset (Fin n), (∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T) ∧
      G.edgeFinset.card + T.card ≤ L + 1 := by
  classical
  have hd (w : ℕ) (hk : k ≤ w) (hN : w < N) (hA : A w = true) : Disjoint (S (a w)) (S (b w)) := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    exact G.loopless.irrefl t (hjoin w hk hN hA t ht t ht')
  have hside (w : ℕ) (hk : k ≤ w) (hN : w < N) (hA : A w = true) :
      (S (a w)).card ≤ 1 ∨ (S (b w)).card ≤ 1 := by
    by_contra! hf
    obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hf.1
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hf.2
    have hJ := hjoin w hk hN hA
    exact hc4 u x v y huv hxy ⟨hJ u hu x hx, (hJ v hv x hx).symm, hJ v hv y hy, (hJ u hu y hy).symm⟩
  have births (u v) (huv : G.Adj u v) := edge_birth n k N r S H a b A u v hr
    (hrH u v huv) (by simp [hrS]) (by simp [hrS]) hinput ha hb horS horH handH hd
  have edgeCount := edge_finset_gate_bound n k N G S a b A hc4 hsmall
    (fun w hk hN => ⟨ha w hk hN, hb w hk hN⟩) hzero horS hjoin hside births
  obtain ⟨T,hT,hcard⟩ := cover_half n k N r G S H a b A hr hrS hrH hinput ha hb
    horS horH hside handH (fun f R B step => dag_union_bound f R B step)
  exact ⟨T,hT,by omega⟩

theorem pairCleanBound : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], (∀ a b c d : Fin n, a ≠ c → b ≠ d → ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) → (∀ x : Fin n → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out⟩ (List.ofFn x) = decide (∃ u v : Fin n, G.Adj u v ∧ x u = true ∧ x v = true)) → (∀ (i : Fin gates.length) (x : Fin n → Bool), (x = (fun _ => false) ∨ (∃ u : Fin n, x = fun z => decide (z = u)) ∨ (∃ u v : Fin n, x = fun z => decide (z = u ∨ z = v))) → (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.and → (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gates, 0⟩ (List.ofFn x)).getD (n + (i : ℕ)) false = true → ∃ u v : Fin n, G.Adj u v ∧ x u = true ∧ x v = true) → ∃ T : Finset (Fin n), (∀ u v : Fin n, G.Adj u v → u ∈ T ∨ v ∈ T) ∧ G.edgeFinset.card + T.card ≤ gates.length + 1 := by
  intro n G inst hc4 gs out ops eval clean
  have he : ∀ x : Fin n → Bool, (PEqualNP.CircuitLowerBounds.Circuit.mk gs out).eval (List.ofFn x) = true ↔ edgeTrue G x := by
    intro x
    rw [eval]
    exact decide_eq_true_iff
  apply total_from_model n (n+1) (n+1+gs.length) (clampWire (n+gs.length) out) gs.length G
    (supports gs) (fun w u v => posRead gs w (pairBits u v) = true)
    (firstWire n gs) (secondWire n gs) (andPos n gs) hc4 (root_bound n gs.length out)
    (root_support_empty G gs out he) (root_hits G gs out he) (support_base gs) (hit_base gs)
  · intro w lo _
    exact clamp_lt w _ (by omega)
  · intro w lo _
    exact clamp_lt w _ (by omega)
  · exact support_or G gs ops clean
  · intro w u v lo hi ha h
    simpa only [pos_gate G gs ops clean w lo hi,ha,Bool.false_eq_true,ite_false,Bool.or_eq_true]
      using h
  · intro w u v lo hi ha h
    simpa only [pos_gate G gs ops clean w lo hi,ha,ite_true,Bool.and_eq_true] using h
  · exact support_and G gs clean
  · exact cross_support G gs ops clean
  · exact gate_partition_count n gs.length (andPos n gs) (supports gs)

end PEqualNP.Outside.L_meta_19026_clean



/-!
The counting argument above is copied from the checked L-meta-1602 through
its theorem pairCleanBound. Only its namespace has changed.
The Singer graph and its identity matching specialize the argument to
the clean-AND hypothesis of R-meta-19026's reduction _53.
-/

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
  PEqualNP.MetaComplexity.NestedCover PEqualNP.GenericRejection PEqualNP.HeptadCover
  PEqualNP.EdgeOwnership PEqualNP.ReadTwo

namespace PEqualNP.Outside.L_meta_19026_clean

private def pointWire (p : Fin 13) : Fin 26 := Fin.castAdd 13 p
private def lineWire (l : Fin 13) : Fin 26 := Fin.natAdd 13 l

private def singerArc (u v : Fin 26) : Prop :=
  u.val < 13 ∧ 13 ≤ v.val ∧ Fin.ofNat 13 u.val ∈ singerLines3 (Fin.ofNat 13 v.val)

private def singerGraph : SimpleGraph (Fin 26) := SimpleGraph.fromRel singerArc

private instance singerAdj : DecidableRel singerGraph.Adj := fun u v => by
  change Decidable (u ≠ v ∧ (singerArc u v ∨ singerArc v u))
  unfold singerArc
  infer_instance

private theorem adjCross : ∀ p l : Fin 13,
    singerGraph.Adj (pointWire p) (lineWire l) ↔ p ∈ singerLines3 l := by
  decide +kernel

private theorem adjPoints : ∀ p q : Fin 13, ¬singerGraph.Adj (pointWire p) (pointWire q) := by
  decide +kernel

private theorem adjLines : ∀ l k : Fin 13, ¬singerGraph.Adj (lineWire l) (lineWire k) := by
  decide +kernel

private theorem adjIff (u v : Fin 26) : singerGraph.Adj u v ↔
    ∃ p l : Fin 13, p ∈ singerLines3 l ∧
      ((u = pointWire p ∧ v = lineWire l) ∨ (v = pointWire p ∧ u = lineWire l)) := by
  have side (i : Fin 26) : (∃ p, i = pointWire p) ∨ (∃ l, i = lineWire l) :=
    Fin.addCases (motive := fun j : Fin (13 + 13) =>
      (∃ p, j = pointWire p) ∨ (∃ l, j = lineWire l))
      (fun p => Or.inl ⟨p, rfl⟩) (fun l => Or.inr ⟨l, rfl⟩) i
  constructor
  · intro h
    rcases side u with ⟨p, rfl⟩ | ⟨l, rfl⟩
    · rcases side v with ⟨q, rfl⟩ | ⟨k, rfl⟩
      · exact (adjPoints p q h).elim
      · exact ⟨p, k, (adjCross p k).1 h, Or.inl ⟨rfl, rfl⟩⟩
    · rcases side v with ⟨q, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨q, l, (adjCross q l).1 h.symm, Or.inr ⟨rfl, rfl⟩⟩
      · exact (adjLines l k h).elim
  · rintro ⟨p,l,h,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
    · exact (adjCross p l).2 h
    · exact ((adjCross p l).2 h).symm

private theorem noFour : PEqualNP.TopForm.NoFourCycle singerGraph := by
  decide +kernel

private theorem edgeCount : singerGraph.edgeFinset.card = 52 := by
  decide +kernel

private theorem pointLineNe : ∀ p l, pointWire p ≠ lineWire l := by decide +kernel
private theorem diag : ∀ i, singerGraph.Adj (pointWire i) (lineWire i) := by decide +kernel
private theorem pointInjective : Function.Injective pointWire := by
  intro a b h
  apply Fin.ext
  exact congrArg (fun i : Fin 26 => i.val) h
private theorem lineInjective : Function.Injective lineWire := by
  intro a b h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change 13 + a.val = 13 + b.val at hv
  omega

private theorem sizeCover (T : Finset (Fin 26))
    (covered : ∀ u v, singerGraph.Adj u v → u ∈ T ∨ v ∈ T) : 13 ≤ T.card := by
  classical
  let pick (i : Fin 13) : Fin 26 := if pointWire i ∈ T then pointWire i else lineWire i
  have inj : Function.Injective pick := by
    intro a b h
    unfold pick at h
    split at h <;> split at h
    · exact pointInjective h
    · exact (pointLineNe a b h).elim
    · exact (pointLineNe b a h.symm).elim
    · exact lineInjective h
  have sub : Finset.univ.image pick ⊆ T := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    by_cases h : pointWire i ∈ T
    · simp [pick, h]
    · simpa [pick, h] using (covered _ _ (diag i)).resolve_left h
  have bound := Finset.card_le_card sub
  simpa [Finset.card_image_of_injective _ inj] using bound

private theorem graphEval {C : Circuit} (hC : ComputesIncidence singerLines3 C)
    (x : Fin 26 → Bool) :
    C.eval (List.ofFn x) =
      decide (∃ u v : Fin 26, singerGraph.Adj u v ∧ x u = true ∧ x v = true) := by
  let X := Finset.univ.filter fun p : Fin 13 => x (pointWire p) = true
  let Y := Finset.univ.filter fun l : Fin 13 => x (lineWire l) = true
  have hmX (p : Fin 13) : p ∈ X ↔ x (pointWire p) = true := by simp [X]
  have hmY (l : Fin 13) : l ∈ Y ↔ x (lineWire l) = true := by simp [Y]
  have eqX (p : Fin 13) : decide (p ∈ X) = x (pointWire p) := by
    rw [Bool.decide_congr (hmX p)]
    cases x (pointWire p) <;> rfl
  have eqY (l : Fin 13) : decide (l ∈ Y) = x (lineWire l) := by
    rw [Bool.decide_congr (hmY l)]
    cases x (lineWire l) <;> rfl
  have input_eq : incidenceInput X Y = List.ofFn x := by
    unfold incidenceInput
    rw [← List.ofFn_fin_append]
    congr 1
    funext k
    refine Fin.addCases (fun p => ?_) (fun l => ?_) k
    · simpa only [Fin.append_left, pointWire] using eqX p
    · simpa only [Fin.append_right, lineWire] using eqY l
  rw [← input_eq, hC X Y]
  unfold incidenceFun
  apply Bool.decide_congr
  constructor
  · rintro ⟨p, hp, l, hl, hI⟩
    exact ⟨pointWire p, lineWire l, (adjIff _ _).2 ⟨p,l,hI,Or.inl ⟨rfl,rfl⟩⟩,
      (hmX p).1 hp, (hmY l).1 hl⟩
  · rintro ⟨u,v,h,hu,hv⟩
    obtain ⟨p,l,hI,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ := (adjIff _ _).1 h
    · exact ⟨p,(hmX p).2 hu,l,(hmY l).2 hv,hI⟩
    · exact ⟨p,(hmX p).2 hv,l,(hmY l).2 hu,hI⟩

private theorem noCycle (a b c d : Fin 26) (hac : a ≠ c) (hbd : b ≠ d) :
    ¬ (singerGraph.Adj a b ∧ singerGraph.Adj b c ∧ singerGraph.Adj c d ∧ singerGraph.Adj d a) := by
  rintro ⟨hab,hbc,hcd,hda⟩
  let S := Finset.univ.filter fun w => singerGraph.Adj a w ∧ singerGraph.Adj c w
  have hS : S.card ≤ 1 := noFour a c hac
  have hb : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hbc.symm⟩
  have hd : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hda.symm, hcd⟩
  exact hbd (Finset.card_le_one.mp hS b hb d hd)

set_option maxHeartbeats 2000000 in
theorem cleanAndLower (C : Circuit) (hM : Monotone2 C)
    (hC : ComputesIncidence singerLines3 C)
    (hClean : ∀ j, isAnd C j → ∀ u v : Fin 26, gateVal 26 C j (pairInput u v) = true →
      ∃ p l : Fin 13, p ∈ singerLines3 l ∧
        ((u = Fin.castAdd 13 p ∧ v = Fin.natAdd 13 l) ∨
         (v = Fin.castAdd 13 p ∧ u = Fin.natAdd 13 l))) :
    64 ≤ C.size := by
  have hmono : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    simpa using (hM g hg).1
  have smallClean (i : Fin C.gates.length) (x : Fin 26 → Bool)
      (hx : x = (fun _ => false) ∨
        (∃ u : Fin 26, x = fun z => decide (z = u)) ∨
        (∃ u v : Fin 26, x = fun z => decide (z = u ∨ z = v)))
      (hop : (C.gates.get i).op = GateOp.and)
      (hv : (Circuit.wires ⟨C.gates, 0⟩ (List.ofFn x)).getD (26 + i.val) false = true) :
      ∃ u v : Fin 26, singerGraph.Adj u v ∧ x u = true ∧ x v = true := by
    have hi : isAnd C i := by
      refine ⟨i.isLt, ?_⟩
      unfold PEqualNP.MetaComplexity.NestedCover.gateAt
      rwa [List.getD_eq_getElem _ _ i.isLt]
    have pairAdj (u v : Fin 26) (h : gateVal 26 C i (pairInput u v) = true) :
        singerGraph.Adj u v := (adjIff _ _).2 (hClean _ hi u v h)
    rcases hx with rfl | ⟨u, rfl⟩ | ⟨u, v, rfl⟩
    · exfalso
      have on : gateVal 26 C i (pairInput 0 0) = true := by
        refine wiresFrom_mono C.gates hmono _ _ (by simp) ?_ _ hv
        intro j h
        by_cases hj : j < 26
        · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn] at h
          exact absurd h Bool.false_ne_true
        · rw [List.getD_eq_default _ _ (by simp; omega)] at h
          exact absurd h Bool.false_ne_true
      exact singerGraph.irrefl (pairAdj 0 0 on)
    · exfalso
      have same : (fun z : Fin 26 => decide (z = u)) = pairInput u u := by
        funext z
        simp [pairInput]
      rw [same] at hv
      exact singerGraph.irrefl (pairAdj u u hv)
    · exact ⟨u,v,pairAdj u v hv,by simp,by simp⟩
  obtain ⟨T, hT, hb⟩ := pairCleanBound 26 singerGraph noCycle C.gates C.output
    (fun g hg => ⟨hmono g hg, (hM g hg).2⟩) (graphEval hC) smallClean
  rw [edgeCount] at hb
  have hc := sizeCover T hT
  change 64 ≤ C.gates.length
  omega

end PEqualNP.Outside.L_meta_19026_clean


namespace PEqualNP.Outside.L_meta_19026_clean

private def degreeRun (gs : List Gate) (d : List ℕ) : List ℕ :=
  gs.foldl (fun acc g => acc ++ [g.lineDegree acc]) d

private theorem degreeRunLength (gs : List Gate) (d : List ℕ) :
    (degreeRun gs d).length = d.length + gs.length := by
  induction gs generalizing d with
  | nil => simp [degreeRun]
  | cons g gs ih =>
    change (degreeRun gs (d ++ [g.lineDegree d])).length = d.length + (g :: gs).length
    rw [ih]
    simp
    omega

private theorem degreeRunGetD (gs : List Gate) (d : List ℕ) (i : ℕ) (hi : i < d.length) :
    (degreeRun gs d).getD i 0 = d.getD i 0 := by
  induction gs generalizing d with
  | nil => rfl
  | cons g gs ih =>
    change (degreeRun gs (d ++ [g.lineDegree d])).getD i 0 = d.getD i 0
    have hl : i < (d ++ [g.lineDegree d]).length := by simp; omega
    rw [ih _ hl, List.getD_append _ _ _ _ hi]

private theorem degreeRunTake (gs : List Gate) (d : List ℕ) (i k : ℕ)
    (hk : k ≤ gs.length) (hi : i < d.length + k) :
    (degreeRun (gs.take k) d).getD i 0 = (degreeRun gs d).getD i 0 := by
  have hl : i < (degreeRun (gs.take k) d).length := by
    rwa [degreeRunLength, List.length_take, Nat.min_eq_left hk]
  conv_rhs => rw [← List.take_append_drop k gs]
  have hsplit : degreeRun (gs.take k ++ gs.drop k) d =
      degreeRun (gs.drop k) (degreeRun (gs.take k) d) := by
    simp only [degreeRun, List.foldl_append]
  rw [hsplit, degreeRunGetD _ _ _ hl]

private theorem isGateOutput {C : Circuit} (hC : ComputesIncidence singerLines3 C) :
    26 ≤ C.output ∧ C.output < 26 + C.size := by
  constructor
  · by_contra! hlo
    let t : Fin 26 := ⟨C.output, hlo⟩
    let x := pairInput t t
    have htrue : C.eval (List.ofFn x) = true := by
      change (wiresFrom C.gates (List.ofFn x)).getD C.output false = true
      have hidx : C.output < (List.ofFn x).length := by simpa using hlo
      rw [getD_wiresFrom_lt _ _ _ hidx, List.getD_eq_getElem _ _ hidx, List.getElem_ofFn]
      simp [x, t, pairInput]
    have hfalse : C.eval (List.ofFn x) = false := by
      rw [graphEval hC x]
      apply decide_eq_false_iff_not.mpr
      rintro ⟨u, v, hadj, hu, hv⟩
      have hu' : u = t := by simpa [x, pairInput] using hu
      have hv' : v = t := by simpa [x, pairInput] using hv
      exact singerGraph.irrefl (hu' ▸ hv' ▸ hadj)
    rw [hfalse] at htrue
    contradiction
  · by_contra! hhi
    let u := pointWire 0
    let v := lineWire 0
    let x := pairInput u v
    have htrue : C.eval (List.ofFn x) = true := by
      rw [graphEval hC x]
      exact decide_eq_true ⟨u, v, diag 0, by simp [x, pairInput], by simp [x, pairInput]⟩
    have hfalse : C.eval (List.ofFn x) = false := by
      change (wiresFrom C.gates (List.ofFn x)).getD C.output false = false
      apply List.getD_eq_default
      rw [length_wiresFrom, List.length_ofFn]
      exact hhi
    rw [hfalse] at htrue
    contradiction

/-- Prefix trimming for the trim input of R-meta-19026's reduction _53. -/
theorem trim (C : Circuit) (hM : Monotone2 C) (hC : ComputesIncidence singerLines3 C) :
    ∃ D : Circuit, Monotone2 D ∧ ComputesIncidence singerLines3 D ∧ D.size ≤ C.size ∧
      D.output + 1 = 26 + D.size ∧
      D.lineDeg 26 (Finset.Ico 13 26) = C.lineDeg 26 (Finset.Ico 13 26) := by
  obtain ⟨hlo,hhi⟩ := isGateOutput hC
  change C.output < 26 + C.gates.length at hhi
  let k := C.output - 26 + 1
  have hk : k ≤ C.gates.length := by dsimp [k]; omega
  have hkOut : C.output < 26 + k := by dsimp [k]; omega
  let D : Circuit := ⟨C.gates.take k, C.output⟩
  have hlen : D.size = k := by
    change (C.gates.take k).length = k
    rw [List.length_take, Nat.min_eq_left hk]
  have hMonD : Monotone2 D := fun g hg => hM g (List.mem_of_mem_take hg)
  have hCompD : ComputesIncidence singerLines3 D := by
    intro X Y
    let x := incidenceInput X Y
    have hx : x.length = 26 := by simp [x, incidenceInput]
    have hsame : D.eval x = C.eval x := by
      change (wiresFrom (C.gates.take k) x).getD C.output false =
        (wiresFrom C.gates x).getD C.output false
      rw [getD_wiresFrom_take _ _ _ _ hk, hx, ite_eq_left hkOut]
    exact hsame.trans (hC X Y)
  have hDegree : D.lineDeg 26 (Finset.Ico 13 26) = C.lineDeg 26 (Finset.Ico 13 26) := by
    let init : List ℕ := (List.range 26).map fun i => if i ∈ Finset.Ico 13 26 then 1 else 0
    change (degreeRun (C.gates.take k) init).getD C.output 0 = (degreeRun C.gates init).getD C.output 0
    apply degreeRunTake _ _ _ _ hk
    simpa [init] using hkOut
  refine ⟨D, hMonD, hCompD, hlen.trans_le hk, ?_, hDegree⟩
  change C.output + 1 = 26 + D.size
  rw [hlen]
  dsimp [k]
  omega

/-- An AND gate may accept a pair only if the pair is incident. -/
abbrev PairClean (C : Circuit) : Prop :=
  ∀ j, isAnd C j → ∀ u v : Fin 26, gateVal 26 C j (pairInput u v) = true →
    ∃ p l : Fin 13, p ∈ singerLines3 l ∧
      ((u = Fin.castAdd 13 p ∧ v = Fin.natAdd 13 l) ∨
       (v = Fin.castAdd 13 p ∧ u = Fin.natAdd 13 l))

/-- The exact target of L-meta-19026 with only the dirty-case input from
R-meta-19026's reduction _53 as a hypothesis. -/
theorem lowerOfDirty
    (dirty : ∀ C : Circuit, Monotone2 C → ComputesIncidence singerLines3 C →
      HasLineDegree 26 (Finset.Ico 13 26) C 2 → C.output + 1 = 26 + C.size →
      C.size ≤ 63 → ¬ PairClean C → False) :
    ∀ C : Circuit, Monotone2 C → ComputesIncidence singerLines3 C →
      HasLineDegree 26 (Finset.Ico 13 26) C 2 → 64 ≤ C.size := by
  intro C hM hC hD
  obtain ⟨D, hm, hc, hs, ho, hd⟩ := trim C hM hC
  have hdeg : HasLineDegree 26 (Finset.Ico 13 26) D 2 := by
    change D.lineDeg 26 (Finset.Ico 13 26) ≤ 2
    rw [hd]
    exact hD
  by_cases hClean : PairClean D
  · exact (cleanAndLower D hm hc hClean).trans hs
  · by_contra! hsmall
    exact dirty D hm hc hdeg ho (by omega) hClean

end PEqualNP.Outside.L_meta_19026_clean


/-!
# Leaf-clean AND gates (Claude Code, L-meta-19026)

The counting model `total_from_model` above only needs a labelling `S` of the wires with
`S (OR) = S a ∪ S b`, `S (AND) = ∅`, and `S a × S b ⊆ E` at AND gates, together with any
relation `H` that propagates the accepted edges. Nothing forces `S` to be the semantic set of
accepted singletons, and nothing forces `H` to mention non-edges.

Here `S` is the SYNTACTIC set of input leaves of the OR-tree below a wire (`leaves`), and `H` is
the set of incident pairs that the wire accepts. A gate counts as an AND of the model only when it
is an AND gate whose two read wires differ (`modelAnd`). An AND gate that reads the same wire
twice, or a single wire, is a copy and is treated like an OR gate.

The bound then holds for every monotone fan-in-two circuit with no constant-true AND gate whose
output accepts every edge and has no input leaf, as soon as every model AND is leaf-clean:
every input leaf of its first operand is adjacent to every input leaf of its second operand.
The circuit does not have to reject anything and its line degree plays no role.
-/

namespace PEqualNP.Outside.L_meta_19026_clean

open PEqualNP.CircuitLowerBounds

/-- A gate of the model is an AND exactly when it is an AND gate reading two distinct wires. -/
def modelAnd (n : ℕ) (gs : List Gate) (w : ℕ) : Bool :=
  andPos n gs w && decide (firstWire n gs w ≠ secondWire n gs w)

lemma firstWire_lt (n : ℕ) (gs : List Gate) (w : ℕ) (hw : 0 < w) : firstWire n gs w < w := by
  unfold firstWire
  exact clamp_lt _ _ hw

lemma secondWire_lt (n : ℕ) (gs : List Gate) (w : ℕ) (hw : 0 < w) : secondWire n gs w < w := by
  unfold secondWire
  exact clamp_lt _ _ hw

/-- The input leaves of the OR-tree below a wire, in the shifted numbering of `posRead`
(wire `0` is the missing wire, wire `i + 1` is input `i` for `i < n`). The tree stops at the
AND gates of the model. -/
def leaves (n : ℕ) (gs : List Gate) (w : ℕ) : Finset (Fin n) :=
  if h0 : w = 0 then ∅
  else if hin : w < n + 1 then {⟨w - 1, by omega⟩}
  else if modelAnd n gs w then ∅
  else leaves n gs (firstWire n gs w) ∪ leaves n gs (secondWire n gs w)
termination_by w
decreasing_by
  · exact firstWire_lt n gs w (by omega)
  · exact secondWire_lt n gs w (by omega)

lemma leaves_zero (n : ℕ) (gs : List Gate) : leaves n gs 0 = ∅ := by
  rw [leaves]
  simp

lemma leaves_input (n : ℕ) (gs : List Gate) (i : ℕ) (hi : i < n) :
    leaves n gs (i + 1) = {⟨i, hi⟩} := by
  rw [leaves]
  simp [show i + 1 < n + 1 by omega]

lemma leaves_gate (n : ℕ) (gs : List Gate) (w : ℕ) (lo : n + 1 ≤ w) :
    leaves n gs w = if modelAnd n gs w then ∅
      else leaves n gs (firstWire n gs w) ∪ leaves n gs (secondWire n gs w) := by
  rw [leaves]
  simp [show w ≠ 0 by omega, show ¬ w < n + 1 by omega]

/-- Gate semantics without any cleanliness hypothesis: only constant-true AND gates are
excluded. -/
lemma pos_gate' {n : ℕ} (gs : List Gate) (ops : binaryOps gs)
    (noConst : ∀ g ∈ gs, g.op = GateOp.and → g.inputs ≠ [])
    (w : ℕ) (lo : n+1 ≤ w) (hi : w < n+1+gs.length) (x : Fin n → Bool) :
    posRead gs w x =
      (if andPos n gs w then
        posRead gs (firstWire n gs w) x && posRead gs (secondWire n gs w) x
       else posRead gs (firstWire n gs w) x || posRead gs (secondWire n gs w) x) := by
  let j := w-(n+1)
  have hj : j < gs.length := by dsimp [j]; omega
  have hw : w = n+j+1 := by dsimp [j]; omega
  have hg := ops _ (List.getElem_mem hj)
  have nonempty : gs[j].op = GateOp.and → gs[j].inputs ≠ [] :=
    noConst _ (List.getElem_mem hj)
  rw [hw]
  simp only [firstWire, secondWire, andPos, gateAt_index gs j hj, Nat.add_sub_cancel, pos_clamp]
  change (wiresFrom gs (List.ofFn x)).getD (n+j) false = _
  have h := getD_wiresFrom_gate gs (List.ofFn x) j hj
  simp only [List.length_ofFn] at h
  rw [h]
  exact binary_eval gs[j].op hg.1 gs[j].inputs hg.2 nonempty
    (fun i => if i < n+j then (wiresFrom gs (List.ofFn x)).getD i false else false)
    (n+j) (by simp)

/-- The same semantics read through the model: a copy gate is an OR of the wire with itself. -/
lemma pos_model {n : ℕ} (gs : List Gate) (ops : binaryOps gs)
    (noConst : ∀ g ∈ gs, g.op = GateOp.and → g.inputs ≠ [])
    (w : ℕ) (lo : n+1 ≤ w) (hi : w < n+1+gs.length) (x : Fin n → Bool) :
    posRead gs w x =
      (if modelAnd n gs w then
        posRead gs (firstWire n gs w) x && posRead gs (secondWire n gs w) x
       else posRead gs (firstWire n gs w) x || posRead gs (secondWire n gs w) x) := by
  rw [pos_gate' gs ops noConst w lo hi x]
  unfold modelAnd
  by_cases hA : andPos n gs w = true
  · by_cases hE : firstWire n gs w = secondWire n gs w
    · simp [hA, hE]
    · simp [hA, hE]
  · simp [hA]

/-- An input leaf is accepted on its own. -/
lemma leaves_accept {n : ℕ} (gs : List Gate) (ops : binaryOps gs)
    (noConst : ∀ g ∈ gs, g.op = GateOp.and → g.inputs ≠ []) :
    ∀ w, w < n+1+gs.length → ∀ u ∈ leaves n gs w, posRead gs w (singletonBits u) = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw u hu
    by_cases h0 : w = 0
    · subst h0
      simp [leaves_zero] at hu
    by_cases hin : w < n + 1
    · obtain ⟨i, rfl⟩ : ∃ i, w = i + 1 := ⟨w - 1, by omega⟩
      have hi : i < n := by omega
      rw [leaves_input n gs i hi, Finset.mem_singleton] at hu
      subst hu
      rw [pos_input gs i hi]
      simp [singletonBits]
    · have lo : n + 1 ≤ w := by omega
      rw [leaves_gate n gs w lo] at hu
      rw [pos_model gs ops noConst w lo hw]
      by_cases hA : modelAnd n gs w = true
      · simp [hA] at hu
      · simp only [hA, Bool.false_eq_true, ite_false, Finset.mem_union] at hu ⊢
        have h1 := firstWire_lt n gs w (by omega)
        have h2 := secondWire_lt n gs w (by omega)
        rcases hu with hu | hu
        · simp [ih _ h1 (by omega) u hu]
        · simp [ih _ h2 (by omega) u hu]

/-- The counting bound for leaf-clean circuits. The circuit only has to accept every edge at
the output and to have no input leaf there. -/
theorem leafCleanBound (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc4 : ∀ a b c d : Fin n, a ≠ c → b ≠ d →
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (gs : List Gate) (out : ℕ) (ops : binaryOps gs)
    (noConst : ∀ g ∈ gs, g.op = GateOp.and → g.inputs ≠ [])
    (hedges : ∀ u v, G.Adj u v →
      (Circuit.mk gs out).eval (List.ofFn (pairBits u v)) = true)
    (hroot : leaves n gs (clampWire (n+gs.length) out) = ∅)
    (hcross : ∀ w, n+1 ≤ w → w < n+1+gs.length → modelAnd n gs w = true →
      ∀ u ∈ leaves n gs (firstWire n gs w), ∀ v ∈ leaves n gs (secondWire n gs w),
        G.Adj u v) :
    ∃ T : Finset (Fin n), (∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T) ∧
      G.edgeFinset.card + T.card ≤ gs.length + 1 := by
  apply total_from_model n (n+1) (n+1+gs.length) (clampWire (n+gs.length) out) gs.length G
    (leaves n gs) (fun w u v => G.Adj u v ∧ posRead gs w (pairBits u v) = true)
    (firstWire n gs) (secondWire n gs) (modelAnd n gs) hc4 (root_bound n gs.length out) hroot
  · intro u v h
    exact ⟨h, by rw [root_read]; exact hedges u v h⟩
  · intro w hw
    by_cases h0 : w = 0
    · subst h0; simp [leaves_zero]
    · obtain ⟨i, rfl⟩ : ∃ i, w = i + 1 := ⟨w - 1, by omega⟩
      rw [leaves_input n gs i (by omega)]
      simp
  · rintro w u v hw ⟨_, h⟩
    by_cases h0 : w = 0
    · subst h0; simp [posRead] at h
    · obtain ⟨i, rfl⟩ : ∃ i, w = i + 1 := ⟨w - 1, by omega⟩
      have hi : i < n := by omega
      rw [pos_input gs i hi] at h
      rw [leaves_input n gs i hi]
      simp only [pairBits, decide_eq_true_eq] at h
      rcases h with h | h
      · left; simp [← h]
      · right; simp [← h]
  · intro w lo _
    exact firstWire_lt n gs w (by omega)
  · intro w lo _
    exact secondWire_lt n gs w (by omega)
  · intro w lo _ hA
    rw [leaves_gate n gs w lo]
    simp [hA]
  · rintro w u v lo hi hA ⟨hadj, h⟩
    rw [pos_model gs ops noConst w lo hi] at h
    simp only [hA, Bool.false_eq_true, ite_false, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inl ⟨hadj, h⟩
    · exact Or.inr ⟨hadj, h⟩
  · rintro w u v lo hi hA ⟨hadj, h⟩
    rw [pos_model gs ops noConst w lo hi] at h
    simp only [hA, ite_true, Bool.and_eq_true] at h
    exact ⟨⟨hadj, h.1⟩, ⟨hadj, h.2⟩⟩
  · intro w lo _ hA
    rw [leaves_gate n gs w lo]
    simp [hA]
  · exact hcross
  · exact gate_partition_count n gs.length (modelAnd n gs) (leaves n gs)

/-- If the output rejects every singleton, it has no input leaf. -/
lemma root_leaves_empty {n : ℕ} (gs : List Gate) (out : ℕ) (ops : binaryOps gs)
    (noConst : ∀ g ∈ gs, g.op = GateOp.and → g.inputs ≠ [])
    (hsingle : ∀ u : Fin n, (Circuit.mk gs out).eval (List.ofFn (singletonBits u)) = false) :
    leaves n gs (clampWire (n+gs.length) out) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  have h := leaves_accept gs ops noConst _ (root_bound n gs.length out) u hu
  rw [root_read, hsingle u] at h
  contradiction

end PEqualNP.Outside.L_meta_19026_clean


/-!
# Reading a circuit through a model, without rewriting it

The gates are not changed. Each gate `w` gets a model operation `A w` and two model operands
`a w`, `b w`, any wires below `w`. The input leaves `mleaves` are computed in the model, and an
arbitrary demand `H w u v` says which incident pairs are routed through `w`. The demand has to be
met at the output, to pass from an OR of the model to at least one operand and from an AND of the
model to both, and to reach an input only through an endpoint of the pair.

A shared wire keeps its own model for all its readers. Re-reading one gate with other operands
costs no gate, so the count of `total_from_model` applies to the circuit as it is.
-/

namespace PEqualNP.Outside.L_meta_19026_clean

open PEqualNP.CircuitLowerBounds

/-- Input leaves of the OR-tree of the model below `w`. -/
def mleaves (n : ℕ) (A : ℕ → Bool) (a b : ℕ → ℕ) (w : ℕ) : Finset (Fin n) :=
  if h0 : w = 0 then ∅
  else if hin : w < n + 1 then {⟨w - 1, by omega⟩}
  else if A w then ∅
  else (if ha : a w < w then mleaves n A a b (a w) else ∅) ∪
    (if hb : b w < w then mleaves n A a b (b w) else ∅)
termination_by w

lemma mleaves_zero (n : ℕ) (A : ℕ → Bool) (a b : ℕ → ℕ) : mleaves n A a b 0 = ∅ := by
  rw [mleaves]
  simp

lemma mleaves_input (n : ℕ) (A : ℕ → Bool) (a b : ℕ → ℕ) (i : ℕ) (hi : i < n) :
    mleaves n A a b (i + 1) = {⟨i, hi⟩} := by
  rw [mleaves]
  simp [show i + 1 < n + 1 by omega]

lemma mleaves_gate (n : ℕ) (A : ℕ → Bool) (a b : ℕ → ℕ) (w : ℕ) (lo : n + 1 ≤ w)
    (ha : a w < w) (hb : b w < w) :
    mleaves n A a b w = if A w then ∅
      else mleaves n A a b (a w) ∪ mleaves n A a b (b w) := by
  rw [mleaves]
  simp [show w ≠ 0 by omega, show ¬ w < n + 1 by omega, ha, hb]

/-- The count for any model and any demand. Nothing is assumed about the gates themselves. -/
theorem modelBound (n len : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc4 : ∀ a b c d : Fin n, a ≠ c → b ≠ d →
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (A : ℕ → Bool) (a b : ℕ → ℕ) (H : ℕ → Fin n → Fin n → Prop) (r : ℕ)
    (hr : r < n + 1 + len)
    (ha : ∀ w, n + 1 ≤ w → w < n + 1 + len → a w < w)
    (hb : ∀ w, n + 1 ≤ w → w < n + 1 + len → b w < w)
    (hroot : mleaves n A a b r = ∅)
    (hdemand : ∀ u v, G.Adj u v → H r u v)
    (hinput : ∀ (i : ℕ) (hi : i < n) u v, H (i + 1) u v → u = ⟨i, hi⟩ ∨ v = ⟨i, hi⟩)
    (hmissing : ∀ u v, ¬ H 0 u v)
    (hor : ∀ w u v, n + 1 ≤ w → w < n + 1 + len → A w = false → H w u v →
      H (a w) u v ∨ H (b w) u v)
    (hand : ∀ w u v, n + 1 ≤ w → w < n + 1 + len → A w = true → H w u v →
      H (a w) u v ∧ H (b w) u v)
    (hcross : ∀ w, n + 1 ≤ w → w < n + 1 + len → A w = true →
      ∀ u ∈ mleaves n A a b (a w), ∀ v ∈ mleaves n A a b (b w), G.Adj u v) :
    ∃ T : Finset (Fin n), (∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T) ∧
      G.edgeFinset.card + T.card ≤ len + 1 := by
  apply total_from_model n (n+1) (n+1+len) r len G (mleaves n A a b) H a b A hc4 hr hroot
    hdemand
  · intro w hw
    by_cases h0 : w = 0
    · subst h0; simp [mleaves_zero]
    · obtain ⟨i, rfl⟩ : ∃ i, w = i + 1 := ⟨w - 1, by omega⟩
      rw [mleaves_input n A a b i (by omega)]
      simp
  · intro w u v hw h
    by_cases h0 : w = 0
    · subst h0; exact (hmissing u v h).elim
    · obtain ⟨i, rfl⟩ : ∃ i, w = i + 1 := ⟨w - 1, by omega⟩
      have hi : i < n := by omega
      rw [mleaves_input n A a b i hi]
      rcases hinput i hi u v h with h | h
      · left; simp [h]
      · right; simp [h]
  · exact ha
  · exact hb
  · intro w lo hi hA
    rw [mleaves_gate n A a b w lo (ha w lo hi) (hb w lo hi)]
    simp [hA]
  · exact hor
  · exact hand
  · intro w lo hi hA
    rw [mleaves_gate n A a b w lo (ha w lo hi) (hb w lo hi)]
    simp [hA]
  · exact hcross
  · exact gate_partition_count n len A (mleaves n A a b)

/-- The model that reads every gate as it is written gives back `leaves`. -/
lemma mleaves_eq_leaves (n : ℕ) (gs : List Gate) :
    ∀ w, mleaves n (modelAnd n gs) (firstWire n gs) (secondWire n gs) w = leaves n gs w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases h0 : w = 0
    · subst h0; rw [mleaves_zero, leaves_zero]
    by_cases hin : w < n + 1
    · obtain ⟨i, rfl⟩ : ∃ i, w = i + 1 := ⟨w - 1, by omega⟩
      rw [mleaves_input n _ _ _ i (by omega), leaves_input n gs i (by omega)]
    · have lo : n + 1 ≤ w := by omega
      have h1 := firstWire_lt n gs w (by omega)
      have h2 := secondWire_lt n gs w (by omega)
      rw [mleaves_gate n _ _ _ w lo h1 h2, leaves_gate n gs w lo, ih _ h1, ih _ h2]

end PEqualNP.Outside.L_meta_19026_clean


/-!
# The plane of order three

`modelLower` is the bound 64 for any circuit read through a leaf-clean model with a demand.
`leafCleanLower` is the case of the identity model with the accepted incident pairs as demand.
Neither needs the circuit to compute the incidence function, nor any bound on its line degree.
`lowerOfLeafDirty` gives the exact target of L-meta-19026 from the refutation of the circuits of
at most 63 gates that contain a constant-true AND gate or an AND gate that is not leaf-clean.
-/

namespace PEqualNP.Outside.L_meta_19026_clean

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GenericRejection
  PEqualNP.HeptadCover

/-- Incidence of two wires of the 26 inputs, written without the private graph. -/
def wireIncident (u v : Fin 26) : Prop :=
  ∃ p l : Fin 13, p ∈ singerLines3 l ∧
    ((u = Fin.castAdd 13 p ∧ v = Fin.natAdd 13 l) ∨ (v = Fin.castAdd 13 p ∧ u = Fin.natAdd 13 l))

theorem modelLower (len : ℕ)
    (A : ℕ → Bool) (a b : ℕ → ℕ) (H : ℕ → Fin 26 → Fin 26 → Prop) (r : ℕ)
    (hr : r < 27 + len)
    (ha : ∀ w, 27 ≤ w → w < 27 + len → a w < w)
    (hb : ∀ w, 27 ≤ w → w < 27 + len → b w < w)
    (hroot : mleaves 26 A a b r = ∅)
    (hdemand : ∀ u v, wireIncident u v → H r u v)
    (hinput : ∀ (i : ℕ) (hi : i < 26) u v, H (i + 1) u v → u = ⟨i, hi⟩ ∨ v = ⟨i, hi⟩)
    (hmissing : ∀ u v, ¬ H 0 u v)
    (hor : ∀ w u v, 27 ≤ w → w < 27 + len → A w = false → H w u v →
      H (a w) u v ∨ H (b w) u v)
    (hand : ∀ w u v, 27 ≤ w → w < 27 + len → A w = true → H w u v →
      H (a w) u v ∧ H (b w) u v)
    (hcross : ∀ w, 27 ≤ w → w < 27 + len → A w = true →
      ∀ u ∈ mleaves 26 A a b (a w), ∀ v ∈ mleaves 26 A a b (b w), wireIncident u v) :
    64 ≤ len := by
  obtain ⟨T, hT, hbound⟩ := modelBound 26 len singerGraph noCycle A a b H r hr ha hb hroot
    (fun u v h => hdemand u v ((adjIff u v).1 h)) hinput hmissing hor hand
    (fun w lo hi hA u hu v hv => (adjIff u v).2 (hcross w lo hi hA u hu v hv))
  rw [edgeCount] at hbound
  have hc := sizeCover T hT
  omega

private theorem pairBitsSymm (u v : Fin 26) : pairBits u v = pairBits v u := by
  funext z
  simp [pairBits, or_comm]

private theorem pairBitsInputAll : ∀ p l : Fin 13,
    List.ofFn (pairBits (pointWire p) (lineWire l)) = incidenceInput {p} {l} := by
  decide +kernel

private theorem pairBitsInput (p l : Fin 13) :
    List.ofFn (pairBits (pointWire p) (lineWire l)) = incidenceInput {p} {l} :=
  pairBitsInputAll p l

theorem leafCleanLower (D : Circuit) (hM : Monotone2 D)
    (noConst : ∀ g ∈ D.gates, g.op = GateOp.and → g.inputs ≠ [])
    (hedges : ∀ p l : Fin 13, p ∈ singerLines3 l → D.eval (incidenceInput {p} {l}) = true)
    (hroot : leaves 26 D.gates (clampWire (26 + D.gates.length) D.output) = ∅)
    (hcross : ∀ w, 27 ≤ w → w < 27 + D.gates.length → modelAnd 26 D.gates w = true →
      ∀ u ∈ leaves 26 D.gates (firstWire 26 D.gates w),
      ∀ v ∈ leaves 26 D.gates (secondWire 26 D.gates w), wireIncident u v) :
    64 ≤ D.size := by
  have ops : binaryOps D.gates := fun g hg => ⟨by simpa using (hM g hg).1, (hM g hg).2⟩
  have hedges' : ∀ u v, singerGraph.Adj u v →
      (Circuit.mk D.gates D.output).eval (List.ofFn (pairBits u v)) = true := by
    intro u v h
    obtain ⟨p, l, hI, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := (adjIff u v).1 h
    · rw [pairBitsInput]; exact hedges p l hI
    · rw [pairBitsSymm, pairBitsInput]; exact hedges p l hI
  obtain ⟨T, hT, hbound⟩ := leafCleanBound 26 singerGraph noCycle D.gates D.output ops noConst
    hedges' hroot (fun w lo hi hA u hu v hv => (adjIff u v).2 (hcross w lo hi hA u hu v hv))
  rw [edgeCount] at hbound
  have hc := sizeCover T hT
  change 64 ≤ D.gates.length
  omega

/-- The exact target, from the refutation of the small circuits that are not leaf-clean. -/
theorem lowerOfLeafDirty
    (dirty : ∀ C : Circuit, Monotone2 C → ComputesIncidence singerLines3 C →
      HasLineDegree 26 (Finset.Ico 13 26) C 2 → C.output + 1 = 26 + C.size →
      C.size ≤ 63 →
      ((∃ g ∈ C.gates, g.op = GateOp.and ∧ g.inputs = []) ∨
        ∃ w, 27 ≤ w ∧ w < 27 + C.gates.length ∧ modelAnd 26 C.gates w = true ∧
          ∃ u ∈ leaves 26 C.gates (firstWire 26 C.gates w),
          ∃ v ∈ leaves 26 C.gates (secondWire 26 C.gates w), ¬ wireIncident u v) → False) :
    ∀ C : Circuit, Monotone2 C → ComputesIncidence singerLines3 C →
      HasLineDegree 26 (Finset.Ico 13 26) C 2 → 64 ≤ C.size := by
  intro C hM hC hD
  obtain ⟨D, hm, hc, hs, ho, hd⟩ := trim C hM hC
  have hdeg : HasLineDegree 26 (Finset.Ico 13 26) D 2 := by
    change D.lineDeg 26 (Finset.Ico 13 26) ≤ 2
    rw [hd]
    exact hD
  by_contra! hsmall
  have hsize : D.size ≤ 63 := by omega
  have ops : binaryOps D.gates := fun g hg => ⟨by simpa using (hm g hg).1, (hm g hg).2⟩
  by_cases hconst : ∃ g ∈ D.gates, g.op = GateOp.and ∧ g.inputs = []
  · exact dirty D hm hc hdeg ho hsize (Or.inl hconst)
  have noConst : ∀ g ∈ D.gates, g.op = GateOp.and → g.inputs ≠ [] :=
    fun g hg hop hnil => hconst ⟨g, hg, hop, hnil⟩
  by_cases hleaf : ∃ w, 27 ≤ w ∧ w < 27 + D.gates.length ∧ modelAnd 26 D.gates w = true ∧
      ∃ u ∈ leaves 26 D.gates (firstWire 26 D.gates w),
      ∃ v ∈ leaves 26 D.gates (secondWire 26 D.gates w), ¬ wireIncident u v
  · exact dirty D hm hc hdeg ho hsize (Or.inr hleaf)
  have hcross : ∀ w, 27 ≤ w → w < 27 + D.gates.length → modelAnd 26 D.gates w = true →
      ∀ u ∈ leaves 26 D.gates (firstWire 26 D.gates w),
      ∀ v ∈ leaves 26 D.gates (secondWire 26 D.gates w), wireIncident u v := by
    intro w lo hi hA u hu v hv
    by_contra hn
    exact hleaf ⟨w, lo, hi, hA, u, hu, v, hv, hn⟩
  have hsingle : ∀ u : Fin 26,
      (Circuit.mk D.gates D.output).eval (List.ofFn (singletonBits u)) = false := by
    intro u
    change D.eval (List.ofFn (singletonBits u)) = false
    rw [graphEval hc]
    apply decide_eq_false_iff_not.mpr
    rintro ⟨x, y, hadj, hx, hy⟩
    have hx' : x = u := by simpa [singletonBits] using hx
    have hy' : y = u := by simpa [singletonBits] using hy
    exact singerGraph.irrefl (hx' ▸ hy' ▸ hadj)
  have hroot := root_leaves_empty (n := 26) D.gates D.output ops noConst hsingle
  have hedges : ∀ p l : Fin 13, p ∈ singerLines3 l → D.eval (incidenceInput {p} {l}) = true := by
    intro p l hI
    rw [← pairBitsInput, graphEval hc]
    exact decide_eq_true ⟨_, _, (adjCross p l).2 hI, by simp [pairBits], by simp [pairBits]⟩
  have := leafCleanLower D hm noConst hedges hroot hcross
  omega


/-- `PairClean` implies leaf-cleanliness and the absence of constant-true AND gates, so
`lowerOfLeafDirty` asks to refute fewer circuits than `lowerOfDirty`. -/
theorem leafCleanOfPairClean (D : Circuit) (hM : Monotone2 D) (hP : PairClean D) :
    (∀ g ∈ D.gates, g.op = GateOp.and → g.inputs ≠ []) ∧
    (∀ w, 27 ≤ w → w < 27 + D.gates.length → modelAnd 26 D.gates w = true →
      ∀ u ∈ leaves 26 D.gates (firstWire 26 D.gates w),
      ∀ v ∈ leaves 26 D.gates (secondWire 26 D.gates w), wireIncident u v) := by
  have ops : binaryOps D.gates := fun g hg => ⟨by simpa using (hM g hg).1, (hM g hg).2⟩
  have noConst : ∀ g ∈ D.gates, g.op = GateOp.and → g.inputs ≠ [] := by
    intro g hg hop hnil
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    have hA : isAnd D j := by
      refine ⟨hj, ?_⟩
      unfold PEqualNP.MetaComplexity.NestedCover.gateAt
      rw [List.getD_eq_getElem _ _ hj]
      exact hop
    have hv : gateVal 26 D j (pairInput 0 0) = true := by
      change (wiresFrom D.gates (List.ofFn (pairInput (0 : Fin 26) 0))).getD (26 + j) false = true
      have h := getD_wiresFrom_gate D.gates (List.ofFn (pairInput (0 : Fin 26) 0)) j hj
      simp only [List.length_ofFn] at h
      rw [h, hop, hnil]
      simp [GateOp.eval]
    obtain ⟨p, l, _, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ := hP j hA 0 0 hv
    · have := congrArg Fin.val (h1.symm.trans h2)
      simp at this
      omega
    · have := congrArg Fin.val (h1.symm.trans h2)
      simp at this
      omega
  refine ⟨noConst, ?_⟩
  intro w lo hi hA u hu v hv
  let j := w - 27
  have hj : j < D.gates.length := by omega
  have hw : w = 26 + j + 1 := by omega
  have hand : andPos 26 D.gates w = true := by
    unfold modelAnd at hA
    simp only [Bool.and_eq_true] at hA
    exact hA.1
  have hop : (PEqualNP.MetaComplexity.NestedCover.gateAt D j).op = GateOp.and := by
    have e : gateAtPos 26 D.gates w = D.gates[j] := by
      rw [hw]
      exact gateAt_index D.gates j hj
    unfold andPos at hand
    rw [e] at hand
    unfold PEqualNP.MetaComplexity.NestedCover.gateAt
    rw [List.getD_eq_getElem _ _ hj]
    cases h : D.gates[j].op <;> simp_all
  have h1 := firstWire_lt 26 D.gates w (by omega)
  have h2 := secondWire_lt 26 D.gates w (by omega)
  have mono := pos_mono (n := 26) D.gates (fun g hg => (ops g hg).1)
  have hfst : posRead D.gates (firstWire 26 D.gates w) (pairBits u v) = true := by
    apply mono _ (singletonBits u) (pairBits u v) _
      (leaves_accept D.gates ops noConst _ (by omega) u hu)
    intro i ht
    simp only [singletonBits, decide_eq_true_eq] at ht
    simp [pairBits, ht]
  have hsnd : posRead D.gates (secondWire 26 D.gates w) (pairBits u v) = true := by
    apply mono _ (singletonBits v) (pairBits u v) _
      (leaves_accept D.gates ops noConst _ (by omega) v hv)
    intro i ht
    simp only [singletonBits, decide_eq_true_eq] at ht
    simp [pairBits, ht]
  have hval : posRead D.gates w (pairBits u v) = true := by
    rw [pos_gate' D.gates ops noConst w lo hi, hand]
    simp [hfst, hsnd]
  have hgate : gateVal 26 D j (pairInput u v) = true := by
    rw [hw] at hval
    exact hval
  exact hP j ⟨hj, hop⟩ u v hgate

abbrev planeGraph : SimpleGraph (Fin 26) := singerGraph

instance planeGraphDecidable : DecidableRel planeGraph.Adj := singerAdj

theorem planeGraphIncidence (u v : Fin 26) : planeGraph.Adj u v ↔ wireIncident u v := adjIff u v

theorem planeGraphNoRectangle (u v w z : Fin 26) (uw : u ≠ w) (vz : v ≠ z) :
    ¬ (planeGraph.Adj u v ∧ planeGraph.Adj v w ∧ planeGraph.Adj w z ∧ planeGraph.Adj z u) :=
  noCycle u v w z uw vz

theorem planeGraphEdges : planeGraph.edgeFinset.card = 52 := edgeCount

theorem planeGraphCover (T : Finset (Fin 26))
    (covers : ∀ u v, planeGraph.Adj u v → u ∈ T ∨ v ∈ T) : 13 ≤ T.card := sizeCover T covers

end PEqualNP.Outside.L_meta_19026_clean

namespace PEqualNP.Outside.L_meta_19026_context

inductive Term (P L : Type) where
  | point : (P → Bool) → Term P L
  | line : (L → Bool) → Term P L
  | target : Term P L
  | both : Term P L → Term P L → Term P L
  | either : Term P L → Term P L → Term P L

namespace Term

variable {P L : Type}

def degree : Term P L → ℕ
  | .point _ => 0
  | .line _ => 1
  | .target => 2
  | .both a b => degree a + degree b
  | .either a b => max (degree a) (degree b)

def eval (p : P) (l : L) (z : Bool) : Term P L → Bool
  | .point f => f p
  | .line f => f l
  | .target => z
  | .both a b => eval p l z a && eval p l z b
  | .either a b => eval p l z a || eval p l z b

theorem evalDegreeZero (t : Term P L) (h : t.degree = 0) (p : P) (l l' : L) (z z' : Bool) :
    eval p l z t = eval p l' z' t := by
  induction t with
  | point f => rfl
  | line f | target => simp [degree] at h
  | both a b ha hb =>
    simp only [degree, Nat.add_eq_zero_iff] at h
    simp only [eval, ha h.1, hb h.2]
  | either a b ha hb =>
    simp only [degree, Nat.max_eq_zero_iff] at h
    simp only [eval, ha h.1, hb h.2]

theorem evalBelowTwo (t : Term P L) (h : t.degree < 2) (p : P) (l : L) (z : Bool) :
    eval p l z t = eval p l false t := by
  induction t with
  | point f | line f => rfl
  | target => simp [degree] at h
  | both a b ha hb =>
    simp only [degree] at h
    simp only [eval, ha (by omega : a.degree < 2), hb (by omega : b.degree < 2)]
  | either a b ha hb =>
    simp only [degree, max_lt_iff] at h
    simp only [eval, ha h.1, hb h.2]

private theorem orDistribute : ∀ a b u v z : Bool,
    ((a || (z && u)) || (b || (z && v))) = ((a || b) || (z && (u || v))) := by decide

private theorem andDistribute : ∀ a b u z : Bool,
    ((a || (z && u)) && b) = ((a && b) || (z && (u && b))) := by decide

theorem pointContext (t : Term P L) (h : t.degree ≤ 2) (empty : L) :
    ∃ context : P → Bool, ∀ p l z,
      eval p l z t = (eval p l false t || (z && context p)) := by
  induction t with
  | point f | line f => exact ⟨fun _ => false, by simp [eval]⟩
  | target => exact ⟨fun _ => true, by simp [eval]⟩
  | either a b ha hb =>
    simp only [degree, max_le_iff] at h
    obtain ⟨u, hu⟩ := ha h.1
    obtain ⟨v, hv⟩ := hb h.2
    refine ⟨fun p => u p || v p, ?_⟩
    intro p l z
    simpa only [eval, hu p l z, hv p l z] using
      orDistribute (eval p l false a) (eval p l false b) (u p) (v p) z
  | both a b ha hb =>
    simp only [degree] at h
    by_cases hA : a.degree < 2
    · by_cases hB : b.degree < 2
      · refine ⟨fun _ => false, ?_⟩
        intro p l z
        simp [eval, evalBelowTwo a hA p l z, evalBelowTwo b hB p l z]
      · have zeroA : a.degree = 0 := by omega
        obtain ⟨v, hv⟩ := hb (by omega)
        refine ⟨fun p => v p && eval p empty false a, ?_⟩
        intro p l z
        have baseA := evalDegreeZero a zeroA p l empty false false
        have evalA := evalDegreeZero a zeroA p l empty z false
        simp only [eval, evalA, baseA, hv p l z]
        rw [Bool.and_comm (eval p empty false a), andDistribute,
          Bool.and_comm (eval p l false b)]
    · have zeroB : b.degree = 0 := by omega
      obtain ⟨u, hu⟩ := ha (by omega)
      refine ⟨fun p => u p && eval p empty false b, ?_⟩
      intro p l z
      have baseB := evalDegreeZero b zeroB p l empty false false
      have evalB := evalDegreeZero b zeroB p l empty z false
      simp only [eval, evalB, baseB, hu p l z, andDistribute]

def emptyOnLines (empty : L) : Term P L → Prop
  | .line f => f empty = false
  | .both a b | .either a b => emptyOnLines empty a ∧ emptyOnLines empty b
  | _ => True

def stripLineFree : Term P L → Term P L
  | .point _ => .point fun _ => false
  | .line f => .line f
  | .target => .target
  | .either a b => .either a.stripLineFree b.stripLineFree
  | .both a b => if a.degree = 0 then .both a b.stripLineFree else .both a.stripLineFree b

private theorem regroupDisjunctions : ∀ a b c d : Bool,
    ((a || b) || (c || d)) = ((a || c) || (b || d)) := by decide

private theorem mulOrLeft : ∀ a b c : Bool, (a && (b || c)) = ((a && b) || (a && c)) := by decide

private theorem mulOrRight : ∀ a b c : Bool, ((a || b) && c) = ((a && c) || (b && c)) := by decide

theorem splitLineFree (t : Term P L) (h : t.degree ≤ 1) (empty : L) (raw : t.emptyOnLines empty)
    (p : P) (l : L) (z : Bool) :
    t.eval p l z = (t.eval p empty z || t.stripLineFree.eval p l z) := by
  induction t with
  | point f => simp [eval, stripLineFree]
  | line f =>
    change f empty = false at raw
    simp [eval, stripLineFree, raw]
  | target => simp [degree] at h
  | either a b ha hb =>
    simp only [degree, max_le_iff] at h
    simp only [emptyOnLines] at raw
    simp only [eval, stripLineFree, ha h.1 raw.1, hb h.2 raw.2, regroupDisjunctions]
  | both a b ha hb =>
    simp only [degree] at h
    simp only [emptyOnLines] at raw
    by_cases hA : a.degree = 0
    · have hB : b.degree ≤ 1 := by omega
      have aEval := evalDegreeZero a hA p l empty z z
      simp only [eval, stripLineFree, ite_eq_left hA, aEval, hb hB raw.2, mulOrLeft]
    · have hA' : a.degree ≤ 1 := by omega
      have hB : b.degree = 0 := by omega
      have bEval := evalDegreeZero b hB p l empty z z
      simp only [eval, stripLineFree, ite_eq_right hA, bEval, ha hA' raw.1, mulOrRight]

def degreeWithUnitTarget : Term P L → ℕ
  | .point _ => 0
  | .line _ | .target => 1
  | .both a b => a.degreeWithUnitTarget + b.degreeWithUnitTarget
  | .either a b => max a.degreeWithUnitTarget b.degreeWithUnitTarget

theorem reweightUnitTarget (t : Term P L) :
    (t.degreeWithUnitTarget = 0 → t.degree = 0) ∧
    (t.degreeWithUnitTarget ≤ 1 → t.degree ≤ 2) := by
  induction t with
  | point f | line f | target => simp [degreeWithUnitTarget, degree]
  | either a b ha hb =>
    simp only [degreeWithUnitTarget, degree, Nat.max_eq_zero_iff, max_le_iff]
    exact ⟨fun h => ⟨ha.1 h.1, hb.1 h.2⟩, fun h => ⟨ha.2 h.1, hb.2 h.2⟩⟩
  | both a b ha hb =>
    simp only [degreeWithUnitTarget, degree]
    refine ⟨?_, ?_⟩
    · intro h
      rw [ha.1 (by omega), hb.1 (by omega)]
    · intro h
      by_cases zeroA : a.degreeWithUnitTarget = 0
      · simpa [ha.1 zeroA] using hb.2 (by omega)
      · have zeroB : b.degreeWithUnitTarget = 0 := by omega
        simpa [hb.1 zeroB] using ha.2 (by omega)

theorem pointContextForUnitTarget (t : Term P L) (h : t.degreeWithUnitTarget ≤ 1) (empty : L) :
    ∃ context : P → Bool, ∀ p l z,
      t.eval p l z = (t.eval p l false || (z && context p)) :=
  t.pointContext (t.reweightUnitTarget.2 h) empty

private theorem boolOrder : ∀ a b c d : Bool, a ≤ c → b ≤ d →
    (a && b) ≤ (c && d) ∧ (a || b) ≤ (c || d) := by decide

def monotonePointAtoms [Preorder P] : Term P L → Prop
  | .point f => Monotone f
  | .both a b | .either a b => a.monotonePointAtoms ∧ b.monotonePointAtoms
  | _ => True

theorem monotoneAtPoints [Preorder P] (t : Term P L) (mono : t.monotonePointAtoms) (l : L) (z : Bool) :
    Monotone (fun p => t.eval p l z) := by
  intro p q hpq
  induction t with
  | point f => exact mono hpq
  | line f | target => exact le_rfl
  | both a b ha hb =>
    exact (boolOrder _ _ _ _ (ha mono.1) (hb mono.2)).1
  | either a b ha hb =>
    exact (boolOrder _ _ _ _ (ha mono.1) (hb mono.2)).2

theorem emptyLinesLe (t : Term P L) (empty : L) (raw : t.emptyOnLines empty)
    (p : P) (l : L) (z : Bool) : t.eval p empty z ≤ t.eval p l z := by
  induction t with
  | point f | target => exact le_rfl
  | line f =>
    change f empty = false at raw
    simp [eval, raw]
  | both a b ha hb => exact (boolOrder _ _ _ _ (ha raw.1) (hb raw.2)).1
  | either a b ha hb => exact (boolOrder _ _ _ _ (ha raw.1) (hb raw.2)).2

private theorem absorbEmpty : ∀ r r0 context z : Bool, r0 ≤ r →
    (r || (z && context)) = (r || (z && (r0 || context))) := by decide

theorem monotonePointContext [Preorder P] (t : Term P L) (h : t.degree ≤ 2) (empty : L)
    (raw : t.emptyOnLines empty) (mono : t.monotonePointAtoms) :
    ∃ context : P → Bool, Monotone context ∧ ∀ p l z,
      t.eval p l z = (t.eval p l false || (z && context p)) := by
  obtain ⟨context, hc⟩ := t.pointContext h empty
  refine ⟨fun p => t.eval p empty true, t.monotoneAtPoints mono empty true, ?_⟩
  intro p l z
  change t.eval p l z = (t.eval p l false || (z && t.eval p empty true))
  rw [hc p l z, hc p empty true, Bool.true_and]
  exact absorbEmpty _ _ _ _ (t.emptyLinesLe empty raw p l false)

end Term

open PEqualNP.CircuitLowerBounds

variable {P L : Type}

def zero : Term P L := .point fun _ => false

def compileGate (wires : List (Term P L)) (gate : Gate) : Term P L :=
  let inputs := gate.inputs.map fun i => wires.getD i zero
  match gate.op with
  | .and => inputs.foldr Term.both (.point fun _ => true)
  | .or => inputs.foldr Term.either zero
  | _ => zero

private theorem mapGetD {α β : Type} (f : α → β) (xs : List α) (k : ℕ) (fallback : α) :
    f (xs.getD k fallback) = (xs.map f).getD k (f fallback) := by
  simp only [List.getD, List.getElem?_map]
  cases xs[k]? <;> rfl

private theorem evalAnds (xs : List (Term P L)) (p : P) (l : L) (z : Bool) :
    (xs.foldr Term.both (.point fun _ => true)).eval p l z =
      (xs.map (Term.eval p l z)).all id := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Term.eval, ih]

private theorem evalOrs (xs : List (Term P L)) (p : P) (l : L) (z : Bool) :
    (xs.foldr Term.either zero).eval p l z = (xs.map (Term.eval p l z)).any id := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Term.eval, ih]

private theorem degreeAnds (xs : List (Term P L)) :
    (xs.foldr Term.both (.point fun _ => true)).degree = (xs.map Term.degree).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Term.degree, ih]

private theorem degreeOrs (xs : List (Term P L)) :
    (xs.foldr Term.either zero).degree = (xs.map Term.degree).foldr max 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Term.degree, ih]

theorem compileGateEval (wires : List (Term P L)) (gate : Gate)
    (mono : gate.op = .and ∨ gate.op = .or) (p : P) (l : L) (z : Bool) :
    (compileGate wires gate).eval p l z = gate.op.eval
      (gate.inputs.map fun i => (wires.map (Term.eval p l z)).getD i false) := by
  have h : (gate.inputs.map fun i => wires.getD i zero).map (Term.eval p l z) =
      (gate.inputs.map fun i => (wires.map (Term.eval p l z)).getD i false) := by
    simp only [List.map_map, Function.comp_def, mapGetD, zero, Term.eval]
  rcases mono with ho | ho <;> simp only [compileGate, ho, GateOp.eval, evalAnds, evalOrs, h]

theorem compileGateDegree (wires : List (Term P L)) (gate : Gate)
    (mono : gate.op = .and ∨ gate.op = .or) :
    (compileGate wires gate).degree = gate.lineDegree (wires.map Term.degree) := by
  have h : (gate.inputs.map fun i => wires.getD i zero).map Term.degree =
      (gate.inputs.map fun i => (wires.map Term.degree).getD i 0) := by
    simp only [List.map_map, Function.comp_def, mapGetD, zero, Term.degree]
  rcases mono with ho | ho <;>
    simp only [compileGate, Gate.lineDegree, ho, degreeAnds, degreeOrs, h] <;> simp [ho]

def compile (target : ℕ) (inputs : List (Term P L)) (gates : List Gate) : List (Term P L) :=
  gates.foldl (fun wires gate => wires ++ [if wires.length = target then .target
    else compileGate wires gate]) inputs

def overrideWires (target : ℕ) (signal : Bool) (inputs : List Bool) (gates : List Gate) : List Bool :=
  gates.foldl (fun wires gate => wires ++ [if wires.length = target then signal
    else gate.op.eval (gate.inputs.map fun i => wires.getD i false)]) inputs

def overrideDegrees (target : ℕ) (inputs : List ℕ) (gates : List Gate) : List ℕ :=
  gates.foldl (fun wires gate => wires ++ [if wires.length = target then 2 else gate.lineDegree wires]) inputs

theorem compileEval (target : ℕ) (inputs : List (Term P L)) (gates : List Gate)
    (mono : ∀ gate ∈ gates, gate.op = .and ∨ gate.op = .or) (p : P) (l : L) (z : Bool) :
    (compile target inputs gates).map (Term.eval p l z) =
      overrideWires target z (inputs.map (Term.eval p l z)) gates := by
  induction gates generalizing inputs with
  | nil => rfl
  | cons gate gates ih =>
    have hGate := mono gate (by simp)
    have hGates : ∀ g ∈ gates, g.op = .and ∨ g.op = .or := fun g hg => mono g (by simp [hg])
    simp only [compile, overrideWires, List.foldl_cons]
    change (compile target (inputs ++ [_]) gates).map _ = overrideWires target z _ gates
    rw [ih _ hGates]
    simp [compileGateEval, hGate, apply_ite, Term.eval]

theorem compileDegrees (target : ℕ) (inputs : List (Term P L)) (gates : List Gate)
    (mono : ∀ gate ∈ gates, gate.op = .and ∨ gate.op = .or) :
    (compile target inputs gates).map Term.degree = overrideDegrees target (inputs.map Term.degree) gates := by
  induction gates generalizing inputs with
  | nil => rfl
  | cons gate gates ih =>
    have hGate := mono gate (by simp)
    have hGates : ∀ g ∈ gates, g.op = .and ∨ g.op = .or := fun g hg => mono g (by simp [hg])
    simp only [compile, overrideDegrees, List.foldl_cons]
    change (compile target (inputs ++ [_]) gates).map _ = overrideDegrees target _ gates
    rw [ih _ hGates]
    simp [compileGateDegree, hGate, apply_ite, Term.degree]

theorem pointContextOfGates (target output : ℕ) (inputs : List (Term P L)) (gates : List Gate)
    (mono : ∀ gate ∈ gates, gate.op = .and ∨ gate.op = .or) (empty : L)
    (bound : (overrideDegrees target (inputs.map Term.degree) gates).getD output 0 ≤ 2) :
    ∃ context : P → Bool, ∀ p l z,
      (overrideWires target z (inputs.map (Term.eval p l z)) gates).getD output false =
        ((overrideWires target false (inputs.map (Term.eval p l false)) gates).getD output false ||
          (z && context p)) := by
  let terms := compile target inputs gates
  let term := terms.getD output zero
  have hDegree : term.degree ≤ 2 := by
    simpa only [term, terms, mapGetD, compileDegrees target inputs gates mono, zero, Term.degree] using bound
  obtain ⟨context, h⟩ := term.pointContext hDegree empty
  refine ⟨context, ?_⟩
  intro p l z
  simpa only [term, terms, mapGetD, compileEval target inputs gates mono, zero, Term.eval] using h p l z

private theorem foldAppends {α β : Type} (next : List β → α → β) (inputs : List β) (gates : List α) :
    ∃ extra, gates.foldl (fun wires gate => wires ++ [next wires gate]) inputs = inputs ++ extra := by
  induction gates generalizing inputs with
  | nil => exact ⟨[], by simp⟩
  | cons gate gates ih =>
    obtain ⟨extra, h⟩ := ih (inputs ++ [next inputs gate])
    exact ⟨next inputs gate :: extra, by simpa [List.append_assoc] using h⟩

private theorem foldOverrideUnchanged {α β : Type} (next : List β → α → β)
    (fallback signal : β) (target : ℕ) (inputs : List β) (gates : List α)
    (original : (gates.foldl (fun wires gate => wires ++ [next wires gate]) inputs).getD target fallback = signal) :
    gates.foldl (fun wires gate => wires ++ [if wires.length = target then signal else next wires gate]) inputs =
      gates.foldl (fun wires gate => wires ++ [next wires gate]) inputs := by
  induction gates generalizing inputs with
  | nil => rfl
  | cons gate gates ih =>
    simp only [List.foldl_cons] at original ⊢
    have first : (if inputs.length = target then signal else next inputs gate) = next inputs gate := by
      by_cases hTarget : inputs.length = target
      · obtain ⟨extra, heq⟩ := foldAppends next (inputs ++ [next inputs gate]) gates
        have inside : target < (inputs ++ [next inputs gate]).length := by simp [← hTarget]
        rw [heq, List.getD_append _ _ _ _ inside, ← hTarget] at original
        simpa [hTarget, List.getD, List.getElem?_append_right] using original.symm
      · simp [hTarget]
    rw [first]
    exact ih _ original

theorem overrideWithOriginalValue (C : Circuit) (input : List Bool) (target : ℕ) :
    overrideWires target ((C.wires input).getD target false) input C.gates = C.wires input := by
  exact foldOverrideUnchanged (fun wires gate => gate.op.eval (gate.inputs.map fun i => wires.getD i false))
    false ((C.wires input).getD target false) target input C.gates rfl

theorem overrideWithOriginalDegree (C : Circuit) (n target : ℕ) (marked : Finset ℕ)
    (h : (C.lineDegrees n marked).getD target 0 = 2) :
    overrideDegrees target ((List.range n).map fun i => if i ∈ marked then 1 else 0) C.gates =
      C.lineDegrees n marked := by
  exact foldOverrideUnchanged (fun (wires : List ℕ) (gate : Gate) => gate.lineDegree wires)
    0 2 target ((List.range n).map fun i => if i ∈ marked then 1 else 0) C.gates h

theorem pointContextOfCircuit (C : Circuit) (inputs : List (Term P L)) (n target : ℕ)
    (marked : Finset ℕ) (mono : IsMonotoneCircuit C) (empty : L)
    (inputsDegree : inputs.map Term.degree = (List.range n).map fun i => if i ∈ marked then 1 else 0)
    (targetDegree : (C.lineDegrees n marked).getD target 0 = 2)
    (bound : HasLineDegree n marked C 2) :
    ∃ context : P → Bool, ∀ p l z,
      (overrideWires target z (inputs.map (Term.eval p l z)) C.gates).getD C.output false =
        ((overrideWires target false (inputs.map (Term.eval p l false)) C.gates).getD C.output false ||
          (z && context p)) := by
  apply pointContextOfGates target C.output inputs C.gates mono empty
  rw [inputsDegree, overrideWithOriginalDegree C n target marked targetDegree]
  exact bound

theorem circuitOutputDecomposition (C : Circuit) (inputs : List (Term P L)) (n target : ℕ)
    (marked : Finset ℕ) (mono : IsMonotoneCircuit C) (empty : L)
    (rawInputs : ∀ t ∈ inputs, t.degree < 2)
    (inputsDegree : inputs.map Term.degree = (List.range n).map fun i => if i ∈ marked then 1 else 0)
    (targetDegree : (C.lineDegrees n marked).getD target 0 = 2)
    (bound : HasLineDegree n marked C 2) :
    ∃ context : P → Bool, ∀ p l,
      let input := inputs.map (Term.eval p l false)
      C.eval input = ((overrideWires target false input C.gates).getD C.output false ||
        (((C.wires input).getD target false) && context p)) := by
  obtain ⟨context, h⟩ :=
    pointContextOfCircuit C inputs n target marked mono empty inputsDegree targetDegree bound
  refine ⟨context, ?_⟩
  intro p l
  let input := inputs.map (Term.eval p l false)
  let signal := (C.wires input).getD target false
  have inputEq : inputs.map (Term.eval p l signal) = input := by
    unfold input
    exact List.map_congr_left (fun t ht => t.evalBelowTwo (rawInputs t ht) p l signal)
  have equality := h p l signal
  rw [inputEq, show signal = (C.wires input).getD target false from rfl,
    overrideWithOriginalValue] at equality
  exact equality

private def validAtoms [Preorder P] (empty : L) (t : Term P L) : Prop :=
  t.emptyOnLines empty ∧ t.monotonePointAtoms

private theorem validConstant [Preorder P] (empty : L) (b : Bool) :
    validAtoms (P := P) empty (.point fun _ => b) := ⟨trivial, monotone_const⟩

private theorem validDefault [Preorder P] (empty : L) (xs : List (Term P L)) (i : ℕ)
    (valid : ∀ t ∈ xs, validAtoms empty t) : validAtoms empty (xs.getD i zero) := by
  induction xs generalizing i with
  | nil => exact validConstant empty false
  | cons x xs ih =>
    cases i with
    | zero => exact valid x (by simp)
    | succ i => exact ih i (fun t ht => valid t (by simp [ht]))

private theorem validFold [Preorder P] (empty : L) (op : Term P L → Term P L → Term P L)
    (validOp : ∀ a b, validAtoms empty a → validAtoms empty b → validAtoms empty (op a b))
    (xs : List (Term P L)) (init : Term P L) (validInit : validAtoms empty init)
    (valid : ∀ t ∈ xs, validAtoms empty t) : validAtoms empty (xs.foldr op init) := by
  induction xs with
  | nil => exact validInit
  | cons t ts ih =>
    exact validOp _ _ (valid t (by simp)) (ih (fun u hu => valid u (by simp [hu])))

private theorem compileGateAtoms [Preorder P] (empty : L) (wires : List (Term P L)) (gate : Gate)
    (mono : gate.op = .and ∨ gate.op = .or) (valid : ∀ t ∈ wires, validAtoms empty t) :
    validAtoms empty (compileGate wires gate) := by
  have inputs : ∀ t ∈ gate.inputs.map (fun i => wires.getD i zero), validAtoms empty t := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    exact validDefault empty wires i valid
  rcases mono with andGate | orGate
  · simp only [compileGate, andGate]
    exact validFold empty Term.both (fun _ _ ha hb => ⟨⟨ha.1, hb.1⟩, ⟨ha.2, hb.2⟩⟩)
      _ _ (validConstant empty true) inputs
  · simp only [compileGate, orGate]
    exact validFold empty Term.either (fun _ _ ha hb => ⟨⟨ha.1, hb.1⟩, ⟨ha.2, hb.2⟩⟩)
      _ _ (validConstant empty false) inputs

private theorem compileAtoms [Preorder P] (empty : L) (target : ℕ)
    (inputs : List (Term P L)) (gates : List Gate)
    (valid : ∀ t ∈ inputs, validAtoms empty t)
    (mono : ∀ g ∈ gates, g.op = .and ∨ g.op = .or) :
    ∀ t ∈ compile target inputs gates, validAtoms empty t := by
  induction gates generalizing inputs with
  | nil => exact valid
  | cons gate gates ih =>
    have hGate := compileGateAtoms empty inputs gate (mono gate (by simp)) valid
    have hNext : ∀ t ∈ inputs ++ [if inputs.length = target then .target else compileGate inputs gate],
        validAtoms empty t := by
      intro t ht
      simp only [List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · exact valid t ht
      · split
        · exact ⟨trivial, trivial⟩
        · exact hGate
    exact ih _ hNext (fun g hg => mono g (by simp [hg]))

theorem monotoneContextOfCircuit [Preorder P] (C : Circuit) (inputs : List (Term P L))
    (n target : ℕ) (marked : Finset ℕ) (mono : IsMonotoneCircuit C) (empty : L)
    (inputAtoms : ∀ t ∈ inputs, t.emptyOnLines empty ∧ t.monotonePointAtoms)
    (inputsDegree : inputs.map Term.degree = (List.range n).map fun i => if i ∈ marked then 1 else 0)
    (targetDegree : (C.lineDegrees n marked).getD target 0 = 2)
    (bound : HasLineDegree n marked C 2) :
    ∃ context : P → Bool, Monotone context ∧ ∀ p l z,
      (overrideWires target z (inputs.map (Term.eval p l z)) C.gates).getD C.output false =
        ((overrideWires target false (inputs.map (Term.eval p l false)) C.gates).getD C.output false ||
          (z && context p)) := by
  let terms := compile target inputs C.gates
  let term := terms.getD C.output zero
  have hDegree : term.degree ≤ 2 := by
    simpa only [term, terms, mapGetD, compileDegrees target inputs C.gates mono, zero, Term.degree,
      inputsDegree, overrideWithOriginalDegree C n target marked targetDegree, HasLineDegree,
      Circuit.lineDeg] using bound
  have atoms := validDefault empty terms C.output (compileAtoms empty target inputs C.gates inputAtoms mono)
  obtain ⟨context, hm, h⟩ := term.monotonePointContext hDegree empty atoms.1 atoms.2
  refine ⟨context, hm, ?_⟩
  intro p l z
  simpa only [term, terms, mapGetD, compileEval target inputs C.gates mono, zero, Term.eval] using h p l z

end PEqualNP.Outside.L_meta_19026_context

namespace PG3NormalizedLeaf

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GenericRejection PEqualNP.HeptadCover
open PEqualNP.TopForm PEqualNP.Outside.L_meta_19026_clean

def leafDirty (C : Circuit) : Prop :=
  ∃ w, 27 ≤ w ∧ w < 27 + C.gates.length ∧ modelAnd 26 C.gates w = true ∧
    ∃ u ∈ leaves 26 C.gates (firstWire 26 C.gates w),
    ∃ v ∈ leaves 26 C.gates (secondWire 26 C.gates w), ¬ wireIncident u v

private theorem singletonAsIncidence : ∀ w : Fin 26,
    (∃ p : Fin 13, List.ofFn (singletonBits w) = incidenceInput {p} (∅ : Finset (Fin 13))) ∨
    (∃ l : Fin 13, List.ofFn (singletonBits w) = incidenceInput (∅ : Finset (Fin 13)) {l}) := by
  decide +kernel

theorem noOutputLeaves (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C) :
    leaves 26 C.gates (clampWire (26 + C.gates.length) C.output) = ∅ := by
  have ops : binaryOps C.gates := fun g hg => ⟨ao.1 g hg, by rw [ao.2.2 g hg]⟩
  have nonconstant : ∀ g ∈ C.gates, g.op = GateOp.and → g.inputs ≠ [] := by
    intro g hg _ empty
    have size := ao.2.2 g hg
    simp [empty] at size
  apply root_leaves_empty C.gates C.output ops nonconstant
  intro w
  change C.eval (List.ofFn (singletonBits w)) = false
  rcases singletonAsIncidence w with ⟨p, points⟩ | ⟨l, lines⟩
  · rw [points, computes]
    simp [incidenceFun]
  · rw [lines, computes]
    simp [incidenceFun]

theorem normalizedCleanLower (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    (clean : ¬ leafDirty C) : 64 ≤ C.size := by
  have monotone : Monotone2 C := fun g hg => ⟨ao.1 g hg, by rw [ao.2.2 g hg]⟩
  have noConst : ∀ g ∈ C.gates, g.op = GateOp.and → g.inputs ≠ [] := by
    intro g hg _ empty
    have size := ao.2.2 g hg
    simp [empty] at size
  have edges : ∀ p l : Fin 13, p ∈ singerLines3 l → C.eval (incidenceInput {p} {l}) = true := by
    intro p l incident
    rw [computes]
    simp [incidenceFun, incident]
  refine leafCleanLower C monotone noConst edges (noOutputLeaves C ao computes) ?_
  intro w lo hi andOp u hu v hv
  by_contra nonincident
  exact clean ⟨w, lo, hi, andOp, u, hu, v, hv, nonincident⟩

theorem lowerFromNormalizedDirty
    (exception : ∀ C : Circuit, IsAO2 26 C → (∀ g ∈ C.gates, g.inputs.Nodup) →
      ComputesIncidence singerLines3 C → C.lineDeg 26 (Finset.Ico 13 26) = 2 →
      C.output + 1 = 26 + C.size → C.size ≤ 63 → leafDirty C → False) :
    ∀ C : Circuit, Monotone2 C → ComputesIncidence singerLines3 C →
      HasLineDegree 26 (Finset.Ico 13 26) C 2 → 64 ≤ C.size := by
  apply PEqualNP.Outside.R_meta_19026_2 PEqualNP.Outside.L_meta_17597
  intro C ao distinct computes degree rooted
  by_cases dirty : leafDirty C
  · by_contra! small
    exact exception C ao distinct computes degree rooted (by omega) dirty
  · exact normalizedCleanLower C ao computes dirty

#print axioms noOutputLeaves
#print axioms normalizedCleanLower
#print axioms lowerFromNormalizedDirty

end PG3NormalizedLeaf

namespace PG3RawLineContext

open PEqualNP.CircuitLowerBounds PEqualNP.EdgeOwnership PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_19026_context PEqualNP.Outside.L_meta_5869

abbrev PlaneSet := Finset (Fin 13)

def inputTerms : List (Term PlaneSet PlaneSet) :=
  List.ofFn (fun p : Fin 13 => Term.point (fun X => decide (p ∈ X))) ++
    List.ofFn (fun l : Fin 13 => Term.line (fun Y => decide (l ∈ Y)))

theorem rawInputs : ∀ t ∈ inputTerms, t.degree < 2 := by
  intro t ht
  simp only [inputTerms, List.mem_append, List.mem_ofFn] at ht
  rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [Term.degree]

theorem inputDegrees : inputTerms.map Term.degree =
    (List.range 26).map (fun w => if w ∈ Finset.Ico 13 26 then 1 else 0) := by decide +kernel

theorem evalInputs (X Y : PlaneSet) (z : Bool) :
    inputTerms.map (Term.eval X Y z) = incidenceInput X Y := by
  simp [inputTerms, incidenceInput, Term.eval]

def incidenceBits (X Y : PlaneSet) (w : Fin (13 + 13)) : Bool :=
  Fin.addCases (motive := fun _ => Bool) (fun p : Fin 13 => decide (p ∈ X)) (fun l : Fin 13 => decide (l ∈ Y)) w

theorem incidenceBits_point (X Y : PlaneSet) (p : Fin 13) :
    incidenceBits X Y (Fin.castAdd 13 p) = decide (p ∈ X) := Fin.addCases_left p

theorem incidenceBits_line (X Y : PlaneSet) (l : Fin 13) :
    incidenceBits X Y (Fin.natAdd 13 l) = decide (l ∈ Y) := Fin.addCases_right l

theorem incidenceBits_eq (X Y : PlaneSet) : List.ofFn (incidenceBits X Y) = incidenceInput X Y := by
  rw [List.ofFn_add (n := 13) (m := 13)]
  exact congrArg₂ List.append (congrArg List.ofFn (funext (incidenceBits_point X Y)))
    (congrArg List.ofFn (funext (incidenceBits_line X Y)))

def rawLineSupport (C : Circuit) (w : ℕ) : PlaneSet :=
  Finset.univ.filter fun l => Fin.natAdd 13 l ∈ orIn 26 C w

theorem rawLineActive (C : Circuit) {w : ℕ} {X Y : PlaneSet} {l : Fin 13}
    (leaf : l ∈ rawLineSupport C w) (on : l ∈ Y) : val C (incidenceInput X Y) w = true := by
  have hu := (Finset.mem_filter.mp leaf).2
  rw [← incidenceBits_eq X Y]
  exact reach_var_val (incidenceBits X Y) w _ (mem_orIn_reach _ hu)
    ((incidenceBits_line X Y l).trans (decide_eq_true on))

def hitsLine (X : PlaneSet) (l : Fin 13) : Prop := ∃ p ∈ X, p ∈ singerLines3 l

def wireValue (C : Circuit) (w : ℕ) (X Y : PlaneSet) : Bool :=
  (C.wires (incidenceInput X Y)).getD w false

def offValue (C : Circuit) (w : ℕ) (X Y : PlaneSet) : Bool :=
  (overrideWires w false (incidenceInput X Y) C.gates).getD C.output false

theorem signalOperands (C : Circuit) (ao : IsAO2 26 C) {j : ℕ}
    (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and) (X Y : PlaneSet) :
    wireValue C (26+j) X Y = true ↔ ∀ b : Fin 2, val C (incidenceInput X Y) (opnd C j b) = true := by
  simpa only [gateVal_eq_val, incidenceBits_eq, val, wireValue] using
    andValOperands ao valid andOp (incidenceBits X Y)

theorem pointDecomposition (C : Circuit) (ao : IsAO2 26 C) {w : ℕ}
    (degree : (C.lineDegrees 26 (Finset.Ico 13 26)).getD w 0 = 2)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2) :
    ∃ context : PlaneSet → Bool, ∀ X Y : PlaneSet,
      C.eval (incidenceInput X Y) = (offValue C w X Y || (wireValue C w X Y && context X)) := by
  have mono : IsMonotoneCircuit C := ao.1
  obtain ⟨context, valid⟩ := circuitOutputDecomposition C inputTerms 26 w (Finset.Ico 13 26)
    mono (∅ : PlaneSet) rawInputs inputDegrees degree bound
  exact ⟨context, fun X Y => by simpa only [evalInputs, wireValue, offValue] using valid X Y⟩

theorem pointOverrideDecomposition (C : Circuit) (ao : IsAO2 26 C) {w : ℕ}
    (degree : (C.lineDegrees 26 (Finset.Ico 13 26)).getD w 0 = 2)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2) :
    ∃ context : PlaneSet → Bool, ∀ X Y : PlaneSet, ∀ z : Bool,
      (overrideWires w z (incidenceInput X Y) C.gates).getD C.output false =
        (offValue C w X Y || (z && context X)) := by
  obtain ⟨context, valid⟩ := pointContextOfCircuit C inputTerms 26 w (Finset.Ico 13 26)
    ao.1 (∅ : PlaneSet) inputDegrees degree bound
  exact ⟨context, fun X Y z => by simpa only [evalInputs, offValue] using valid X Y z⟩

theorem hittingAlternative {X : PlaneSet} {L R : PlaneSet}
    (pairHits : ∀ l ∈ L, ∀ r ∈ R, hitsLine X l ∨ hitsLine X r) :
    (∀ l ∈ L, hitsLine X l) ∨ (∀ r ∈ R, hitsLine X r) := by
  classical
  by_cases all : ∀ l ∈ L, hitsLine X l
  · exact Or.inl all
  · push Not at all
    obtain ⟨l, hl, miss⟩ := all
    exact Or.inr (fun r hr => (pairHits l hl r hr).resolve_left miss)

theorem twoLineFactors (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    {j : ℕ} (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    {context : PlaneSet → Bool}
    (decompose : ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) =
      (offValue C (26+j) X Y || (wireValue C (26+j) X Y && context X)))
    (X : PlaneSet) (active : context X = true) :
    (∀ l ∈ rawLineSupport C (opnd C j 0), hitsLine X l) ∨
    (∀ l ∈ rawLineSupport C (opnd C j 1), hitsLine X l) := by
  apply hittingAlternative
  intro left hleft right hright
  by_contra neither
  have misses := not_or.mp neither
  let Y : PlaneSet := {left, right}
  have noIncidence : incidenceFun singerLines3 X Y = false := by
    apply decide_eq_false_iff_not.mpr
    rintro ⟨p, hp, l, hl, incident⟩
    simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact misses.1 ⟨p, hp, incident⟩
    · exact misses.2 ⟨p, hp, incident⟩
  have leftOn := rawLineActive C (X := X) (Y := Y) hleft (by simp [Y])
  have rightOn := rawLineActive C (X := X) (Y := Y) hright (by simp [Y])
  have signalOn : wireValue C (26+j) X Y = true := (signalOperands C ao valid andOp X Y).mpr (by
    intro b
    fin_cases b
    · exact leftOn
    · exact rightOn)
  have outputTrue := decompose X Y
  rw [computes X Y, noIncidence, signalOn, active, Bool.true_and, Bool.or_true] at outputTrue
  exact Bool.false_ne_true outputTrue

def commonPoints (L : PlaneSet) : PlaneSet :=
  Finset.univ.filter fun p => ∀ l ∈ L, p ∈ singerLines3 l

private theorem lineIntersection : ∀ a b : Fin 13, a ≠ b →
    (singerLines3 a ∩ singerLines3 b).card ≤ 1 := by decide +kernel

theorem commonPointsAtMostOne (L : PlaneSet) (many : 2 ≤ L.card) : (commonPoints L).card ≤ 1 := by
  obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
  have restrict : commonPoints L ⊆ singerLines3 a ∩ singerLines3 b := by
    intro p hp
    have all := (Finset.mem_filter.mp hp).2
    exact Finset.mem_inter.mpr ⟨all a ha, all b hb⟩
  exact (Finset.card_le_card restrict).trans (lineIntersection a b ne)

theorem twoPointSingletonsForContext (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    {j : ℕ} (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    (left : 2 ≤ (rawLineSupport C (opnd C j 0)).card)
    (right : 2 ≤ (rawLineSupport C (opnd C j 1)).card) (context : PlaneSet → Bool)
    (decompose : ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) =
      (offValue C (26+j) X Y || (wireValue C (26+j) X Y && context X))) :
    (Finset.univ.filter (fun p : Fin 13 => context {p} = true)).card ≤ 2 := by
  classical
  let L := rawLineSupport C (opnd C j 0)
  let R := rawLineSupport C (opnd C j 1)
  have cover : (Finset.univ.filter (fun p : Fin 13 => context {p} = true)) ⊆ commonPoints L ∪ commonPoints R := by
    intro p hp
    rcases twoLineFactors C ao computes valid andOp decompose {p} (Finset.mem_filter.mp hp).2 with hit | hit
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hitsLine] using hit⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hitsLine] using hit⟩)
  have count := (Finset.card_le_card cover).trans (Finset.card_union_le (commonPoints L) (commonPoints R))
  have a := commonPointsAtMostOne L left
  have b := commonPointsAtMostOne R right
  omega

theorem onePointSingletonForSharedLines (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    {j : ℕ} (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    (shared : 2 ≤ (rawLineSupport C (opnd C j 0) ∩ rawLineSupport C (opnd C j 1)).card)
    (context : PlaneSet → Bool) (decompose : ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) =
      (offValue C (26+j) X Y || (wireValue C (26+j) X Y && context X))) :
    (Finset.univ.filter (fun p : Fin 13 => context {p} = true)).card ≤ 1 := by
  let common := rawLineSupport C (opnd C j 0) ∩ rawLineSupport C (opnd C j 1)
  have few : (commonPoints common).card ≤ 1 := commonPointsAtMostOne common shared
  apply (Finset.card_le_card ?_).trans few
  intro p hp
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro l hl
  rcases twoLineFactors C ao computes valid andOp decompose {p} (Finset.mem_filter.mp hp).2 with left | right
  · simpa [hitsLine] using left l (Finset.mem_inter.mp hl).1
  · simpa [hitsLine] using right l (Finset.mem_inter.mp hl).2

theorem twoPointSingletons (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    {j : ℕ} (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    (degree : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2)
    (left : 2 ≤ (rawLineSupport C (opnd C j 0)).card)
    (right : 2 ≤ (rawLineSupport C (opnd C j 1)).card) :
    ∃ context : PlaneSet → Bool,
      (∀ X Y : PlaneSet, C.eval (incidenceInput X Y) =
        (offValue C (26+j) X Y || (wireValue C (26+j) X Y && context X))) ∧
      (Finset.univ.filter (fun p : Fin 13 => context {p} = true)).card ≤ 2 := by
  obtain ⟨context, decompose⟩ := pointDecomposition C ao degree bound
  exact ⟨context, decompose, twoPointSingletonsForContext C ao computes valid andOp left right context decompose⟩

private noncomputable def linesMissing (X : PlaneSet) : PlaneSet := by
  classical
  exact Finset.univ.filter fun l => ¬ hitsLine X l

private theorem missRejects (X : PlaneSet) : incidenceFun singerLines3 X (linesMissing X) = false := by
  classical
  apply decide_eq_false_iff_not.mpr
  rintro ⟨p, hp, l, hl, hit⟩
  exact (Finset.mem_filter.mp hl).2 ⟨p, hp, hit⟩

private theorem subsetMisses {X Y : PlaneSet} (reject : incidenceFun singerLines3 X Y = false) : Y ⊆ linesMissing X := by
  classical
  intro l hl
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rintro ⟨p, hp, hit⟩
  exact (decide_eq_false_iff_not.mp reject) ⟨p, hp, l, hl, hit⟩

theorem wireMonotone (C : Circuit) (ao : IsAO2 26 C) {X Y L R : PlaneSet}
    (morePoints : X ⊆ Y) (moreLines : L ⊆ R)
    (w : ℕ) (on : val C (incidenceInput X L) w = true) : val C (incidenceInput Y R) w = true := by
  have mono : Monotone2 C := fun g hg => ⟨ao.1 g hg, (ao.2.2 g hg).le⟩
  have inputs : ∀ u, incidenceBits X L u = true → incidenceBits Y R u = true := by
    intro u
    refine Fin.addCases (m := 13) (n := 13) ?_ ?_ u
    · intro p
      simpa only [incidenceBits_point, decide_eq_true_eq] using (fun h : p ∈ X => morePoints h)
    · intro l
      simpa only [incidenceBits_line, decide_eq_true_eq] using (fun h : l ∈ L => moreLines h)
  rw [← incidenceBits_eq Y R]
  rw [← incidenceBits_eq X L] at on
  exact PEqualNP.Outside.L_meta_19006.Helpers.wires_mono C mono _ _ inputs w on

theorem lineMonotone (C : Circuit) (ao : IsAO2 26 C) (X : PlaneSet) {L R : PlaneSet} (sub : L ⊆ R)
    (w : ℕ) (on : val C (incidenceInput X L) w = true) : val C (incidenceInput X R) w = true :=
  wireMonotone C ao (Finset.Subset.refl X) sub w on

theorem safeOperandAtPoints (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    {j : ℕ} (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    {context : PlaneSet → Bool}
    (decompose : ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) =
      (offValue C (26+j) X Y || (wireValue C (26+j) X Y && context X)))
    (X : PlaneSet) (active : context X = true) :
    ∃ b : Fin 2, ∀ Y : PlaneSet, incidenceFun singerLines3 X Y = false →
      val C (incidenceInput X Y) (opnd C j b) = false := by
  have inactive : wireValue C (26+j) X (linesMissing X) = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    have contrad := decompose X (linesMissing X)
    rw [computes, missRejects, on, active, Bool.true_and, Bool.or_true] at contrad
    exact Bool.false_ne_true contrad
  have chooseSide : ∃ b : Fin 2,
      val C (incidenceInput X (linesMissing X)) (opnd C j b) = false := by
    by_contra noSide
    have both (b : Fin 2) : val C (incidenceInput X (linesMissing X)) (opnd C j b) = true := by
      cases atB : val C (incidenceInput X (linesMissing X)) (opnd C j b) with
      | false => exact (noSide ⟨b, atB⟩).elim
      | true => rfl
    have on := (signalOperands C ao valid andOp X (linesMissing X)).mpr both
    exact Bool.false_ne_true (inactive.symm.trans on)
  obtain ⟨b, off⟩ := chooseSide
  refine ⟨b, fun Y rejected => Bool.eq_false_iff.mpr (fun on => ?_)⟩
  exact Bool.false_ne_true (off.symm.trans (lineMonotone C ao X (subsetMisses rejected) _ on))

theorem replaceByPointSelectedOperand (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    {j : ℕ} (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    {context : PlaneSet → Bool}
    (decompose : ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) =
      (offValue C (26+j) X Y || (wireValue C (26+j) X Y && context X))) :
    ∃ choose : PlaneSet → Fin 2, ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) =
      (offValue C (26+j) X Y || (val C (incidenceInput X Y) (opnd C j (choose X)) && context X)) := by
  classical
  have choose (X : PlaneSet) : ∃ b : Fin 2, ∀ Y : PlaneSet, C.eval (incidenceInput X Y) =
      (offValue C (26+j) X Y || (val C (incidenceInput X Y) (opnd C j b) && context X)) := by
    by_cases active : context X = true
    · obtain ⟨b, safe⟩ := safeOperandAtPoints C ao computes valid andOp decompose X active
      refine ⟨b, fun Y => Bool.eq_iff_iff.mpr ?_⟩
      simp only [active, Bool.and_true, Bool.or_eq_true_iff]
      constructor
      · intro out
        rw [decompose, active, Bool.and_true, Bool.or_eq_true_iff] at out
        exact out.imp id (fun on => (signalOperands C ao valid andOp X Y).mp on b)
      · rintro (off | chosen)
        · rw [decompose, off, Bool.true_or]
        · rw [computes]
          cases computed : incidenceFun singerLines3 X Y with
          | false => exact (Bool.false_ne_true ((safe Y computed).symm.trans chosen)).elim
          | true => rfl
    · have off := Bool.eq_false_iff.mpr active
      exact ⟨0, fun Y => by simp only [decompose X Y, off, Bool.and_false, Bool.or_false]⟩
  exact ⟨fun X => (choose X).choose, fun X => (choose X).choose_spec⟩

#print axioms twoLineFactors
#print axioms twoPointSingletons
#print axioms replaceByPointSelectedOperand

end PG3RawLineContext

namespace PG3SilentGate

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity
open PEqualNP.TopForm PEqualNP.Outside.L_meta_19026_clean PEqualNP.Outside.L_meta_19026_context
open PG3RawLineContext PG3NormalizedLeaf

def silent : Gate := ⟨GateOp.or, []⟩

def disable (C : Circuit) (j : ℕ) : Circuit := ⟨C.gates.set j silent, C.output⟩

private def appendValue (wires : List Bool) (gate : Gate) : List Bool :=
  wires ++ [gate.op.eval (gate.inputs.map fun i => wires.getD i false)]

private theorem overrideBeforePrefix (gs : List Gate) (inputs : List Bool) (w : ℕ) (signal : Bool)
    (before : w < inputs.length) : overrideWires w signal inputs gs = gs.foldl appendValue inputs := by
  induction gs generalizing inputs with
  | nil => rfl
  | cons g gs ih =>
    rw [overrideWires, List.foldl_cons, List.foldl_cons]
    have distinct : inputs.length ≠ w := by omega
    simp only [ite_eq_right distinct]
    change overrideWires w signal (appendValue inputs g) gs = gs.foldl appendValue (appendValue inputs g)
    exact ih _ (by simp [appendValue]; omega)

private theorem disableWires (gs : List Gate) (inputs : List Bool) (j : ℕ) :
    (gs.set j silent).foldl appendValue inputs = overrideWires (inputs.length+j) false inputs gs := by
  induction gs generalizing inputs j with
  | nil => rfl
  | cons g gs ih =>
    cases j with
    | zero =>
      simp only [List.set_cons_zero, List.foldl_cons, Nat.add_zero]
      rw [overrideWires, List.foldl_cons]
      simp only [ite_true, appendValue, silent]
      change gs.foldl appendValue (inputs ++ [false]) = overrideWires inputs.length false (inputs ++ [false]) gs
      exact (overrideBeforePrefix gs _ _ false (by simp)).symm
    | succ j =>
      simp only [List.set_cons_succ, List.foldl_cons]
      rw [overrideWires, List.foldl_cons]
      have distinct : inputs.length ≠ inputs.length + (j+1) := by omega
      simp only [ite_eq_right distinct]
      change (gs.set j silent).foldl appendValue (appendValue inputs g) =
        overrideWires (inputs.length + (j+1)) false (appendValue inputs g) gs
      rw [ih]
      congr 1
      simp [appendValue]
      omega

theorem disableEval (C : Circuit) (j : ℕ) (X Y : PlaneSet) :
    (disable C j).eval (incidenceInput X Y) = offValue C (26+j) X Y := by
  unfold disable offValue Circuit.eval
  change ((C.gates.set j silent).foldl appendValue (incidenceInput X Y)).getD C.output false = _
  rw [disableWires]
  simp [incidenceInput]

theorem overrideMonotoneSignal (gs : List Gate) (mono : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (inputs : List Bool) (w out : ℕ) {z₁ z₂ : Bool} (signals : z₁ = true → z₂ = true) :
    (overrideWires w z₁ inputs gs).getD out false = true →
      (overrideWires w z₂ inputs gs).getD out false = true := by
  induction gs generalizing inputs with
  | nil => exact id
  | cons g gs ih =>
    have tail : ∀ gate ∈ gs, gate.op = GateOp.and ∨ gate.op = GateOp.or :=
      fun gate mem => mono gate (List.mem_cons_of_mem g mem)
    by_cases here : inputs.length = w
    · unfold overrideWires
      simp only [List.foldl_cons, here, ite_true]
      change (overrideWires w z₁ (inputs ++ [z₁]) gs).getD out false = true →
        (overrideWires w z₂ (inputs ++ [z₂]) gs).getD out false = true
      rw [overrideBeforePrefix _ _ _ _ (by simp [← here]), overrideBeforePrefix _ _ _ _ (by simp [← here])]
      apply wiresFrom_mono gs tail _ _ (by simp) _ out
      intro i on
      by_cases earlier : i < inputs.length
      · simpa only [List.getD_append _ _ _ _ earlier] using on
      · rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_gt earlier)] at on ⊢
        cases distance : i - inputs.length with
        | zero => exact signals (by simpa [distance] using on)
        | succ k =>
          rw [distance] at on
          cases k <;> exact on
    · unfold overrideWires
      simp only [List.foldl_cons, ite_eq_right here]
      change (overrideWires w z₁ (appendValue inputs g) gs).getD out false = true →
        (overrideWires w z₂ (appendValue inputs g) gs).getD out false = true
      exact ih tail _

theorem getDSetOther {α : Type*} (xs : List α) (a d : α) {j i : ℕ} (neq : i ≠ j) :
    (xs.set j a).getD i d = xs.getD i d := by
  by_cases valid : i < xs.length
  · rw [List.getD_eq_getElem _ _ (by simpa using valid), List.getD_eq_getElem _ _ valid]
    exact List.getElem_set_of_ne (Ne.symm neq) _ _
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt valid),
      List.getD_eq_default _ _ (Nat.le_of_not_lt valid)]

theorem getDSetSame {α : Type*} (xs : List α) (a d : α) {j : ℕ} (valid : j < xs.length) :
    (xs.set j a).getD j d = a := by
  rw [List.getD_eq_getElem _ _ (by simpa using valid)]
  simp

def replaceGate (C : Circuit) (j : ℕ) (gate : Gate) : Circuit := ⟨C.gates.set j gate, C.output⟩

private def valueInPrefix (gs : List Gate) (inputs : List Bool) (j : ℕ) (gate : Gate) : Bool :=
  gate.op.eval (gate.inputs.map fun w => (wiresFrom (gs.take j) inputs).getD w false)

private theorem replaceWires (gs : List Gate) (inputs : List Bool) (j : ℕ) (gate : Gate) :
    wiresFrom (gs.set j gate) inputs = overrideWires (inputs.length+j) (valueInPrefix gs inputs j gate) inputs gs := by
  induction gs generalizing inputs j with
  | nil => rfl
  | cons g gs ih =>
    cases j with
    | zero =>
      simp only [List.set_cons_zero, Nat.add_zero, valueInPrefix, List.take_zero]
      let z := gate.op.eval (gate.inputs.map fun w => inputs.getD w false)
      change wiresFrom gs (inputs ++ [z]) = overrideWires inputs.length z inputs (g :: gs)
      rw [overrideWires, List.foldl_cons]
      simp only [ite_true]
      change gs.foldl appendValue (inputs ++ [z]) = overrideWires inputs.length z (inputs ++ [z]) gs
      exact (overrideBeforePrefix gs _ _ z (by simp)).symm
    | succ j =>
      simp only [List.set_cons_succ]
      rw [overrideWires, List.foldl_cons, ite_eq_right (by omega : inputs.length ≠ inputs.length + (j+1))]
      change wiresFrom (gs.set j gate) (appendValue inputs g) =
        overrideWires (inputs.length+(j+1)) (valueInPrefix (g :: gs) inputs (j+1) gate) (appendValue inputs g) gs
      rw [ih]
      have same : valueInPrefix (g :: gs) inputs (j+1) gate =
          valueInPrefix gs (appendValue inputs g) j gate := rfl
      rw [same]
      congr 1
      simp [appendValue]
      omega

theorem replaceGateEval (C : Circuit) (j : ℕ) (gate : Gate) (valid : j < C.gates.length)
    (earlier : ∀ w ∈ gate.inputs, w < 26+j) (X Y : PlaneSet) :
    (replaceGate C j gate).eval (incidenceInput X Y) =
      (overrideWires (26+j) (gate.op.eval (gate.inputs.map fun w => wireValue C w X Y))
        (incidenceInput X Y) C.gates).getD C.output false := by
  let input := incidenceInput X Y
  change (wiresFrom (C.gates.set j gate) input).getD C.output false = _
  rw [replaceWires]
  have length : input.length = 26 := by simp [input, incidenceInput]
  rw [length]
  have same : valueInPrefix C.gates input j gate = gate.op.eval (gate.inputs.map fun w => wireValue C w X Y) := by
    unfold valueInPrefix
    congr 1
    apply List.map_congr_left
    intro w hw
    rw [getD_wiresFrom_take _ _ _ _ valid.le, length, ite_eq_left (earlier w hw)]
    rfl
  rw [same]

theorem replaceLeaves (C : Circuit) (n j : ℕ) (gate : Gate)
    (same : leaves n (replaceGate C j gate).gates (n+1+j) = leaves n C.gates (n+1+j)) :
    ∀ w, leaves n (replaceGate C j gate).gates w = leaves n C.gates w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases small : w < n + 1
    · by_cases zero : w = 0
      · simp [zero, leaves_zero]
      · let i := w-1
        have shape : w = i+1 := by dsimp [i]; omega
        have hi : i < n := by omega
        rw [shape, leaves_input _ _ _ hi, leaves_input _ _ _ hi]
    · have lo : n+1 ≤ w := Nat.le_of_not_gt small
      by_cases target : w = n+1+j
      · exact target.symm ▸ same
      · rw [leaves_gate _ _ _ lo, leaves_gate _ _ _ lo]
        have atGate : gateAtPos n (replaceGate C j gate).gates w = gateAtPos n C.gates w := by
          unfold gateAtPos replaceGate
          exact getDSetOther _ _ _ (by omega)
        have left : firstWire n (replaceGate C j gate).gates w = firstWire n C.gates w := by simp only [firstWire, atGate]
        have right : secondWire n (replaceGate C j gate).gates w = secondWire n C.gates w := by simp only [secondWire, atGate]
        have test : modelAnd n (replaceGate C j gate).gates w = modelAnd n C.gates w := by
          simp only [modelAnd, andPos, atGate, left, right]
        rw [test, left, right, ih _ (firstWire_lt _ _ _ (by omega)), ih _ (secondWire_lt _ _ _ (by omega))]

theorem disableLeaves (C : Circuit) (n j : ℕ) (valid : j < C.gates.length)
    (andModel : modelAnd n C.gates (n+1+j) = true) :
    ∀ w, leaves n (disable C j).gates w = leaves n C.gates w := by
  apply replaceLeaves C n j silent
  have atGate : gateAtPos n (replaceGate C j silent).gates (n+1+j) = silent := by
    simpa only [replaceGate, gateAtPos, Nat.add_sub_cancel_left] using
      (getDSetSame C.gates silent (⟨GateOp.or, []⟩ : Gate) valid)
  rw [leaves_gate n (replaceGate C j silent).gates (n+1+j) (by omega),
    leaves_gate n C.gates (n+1+j) (by omega), andModel]
  simp only [modelAnd, andPos, firstWire, secondWire, atGate]
  simp [silent, clampWire, leaves_zero]

theorem replacementLeafBound (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    (j : ℕ) (valid : j < C.gates.length) (gate : Gate)
    (operation : gate.op = GateOp.and ∨ gate.op = GateOp.or) (binary : gate.inputs.length ≤ 2)
    (notTrue : gate.op = GateOp.and → gate.inputs ≠ [])
    (only : ∀ w, 27 ≤ w → w < 27 + C.gates.length → modelAnd 26 C.gates w = true → w ≠ 27+j →
      ∀ u ∈ leaves 26 C.gates (firstWire 26 C.gates w),
      ∀ v ∈ leaves 26 C.gates (secondWire 26 C.gates w), wireIncident u v)
    (preserved : ∀ w, leaves 26 (replaceGate C j gate).gates w = leaves 26 C.gates w)
    (edges : ∀ p l : Fin 13, p ∈ singerLines3 l → (replaceGate C j gate).eval (incidenceInput {p} {l}) = true)
    (newClean : let gs := (replaceGate C j gate).gates
      modelAnd 26 gs (27+j) = true → ∀ u ∈ leaves 26 gs (firstWire 26 gs (27+j)),
        ∀ v ∈ leaves 26 gs (secondWire 26 gs (27+j)), wireIncident u v) : 64 ≤ C.size := by
  let D := replaceGate C j gate
  have len : D.gates.length = C.gates.length := by simp [D, replaceGate]
  have unchanged : ∀ i < D.gates.length, i ≠ j → D.gates.getD i gate = C.gates.getD i gate := by
    intro i _ different
    exact getDSetOther C.gates gate gate different
  have models : ∀ g ∈ D.gates, g = gate ∨ g ∈ C.gates := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    by_cases same : i = j
    · subst i
      left
      exact (List.getD_eq_getElem D.gates gate hi).symm.trans (getDSetSame C.gates gate gate valid)
    · right
      have src : i < C.gates.length := by omega
      rw [← List.getD_eq_getElem D.gates gate hi, unchanged i hi same, List.getD_eq_getElem C.gates gate src]
      exact List.getElem_mem src
  have mono : Monotone2 D := by
    intro g hg
    rcases models g hg with rfl | original
    · exact ⟨operation, binary⟩
    · exact ⟨ao.1 g original, (ao.2.2 g original).le⟩
  have nonconstant : ∀ g ∈ D.gates, g.op = GateOp.and → g.inputs ≠ [] := by
    intro g hg andOp empty
    rcases models g hg with rfl | original
    · exact notTrue andOp empty
    · have length := ao.2.2 g original
      simp [empty] at length
  have root : leaves 26 D.gates (clampWire (26+D.gates.length) D.output) = ∅ := by
    change leaves 26 (replaceGate C j gate).gates (clampWire (26+D.gates.length) C.output) = ∅
    rw [preserved, len]
    exact noOutputLeaves C ao computes
  have bound := leafCleanLower D mono nonconstant edges root (by
    intro w lo hi andOp u hu v hv
    by_cases same : w = 27+j
    · subst w
      exact newClean andOp u hu v hv
    have atGate : gateAtPos 26 D.gates w = gateAtPos 26 C.gates w := by
      unfold gateAtPos
      exact getDSetOther _ _ _ (by omega)
    have left : firstWire 26 D.gates w = firstWire 26 C.gates w := by simp only [firstWire, atGate]
    have right : secondWire 26 D.gates w = secondWire 26 C.gates w := by simp only [secondWire, atGate]
    have lift : modelAnd 26 C.gates w = true := by
      simpa only [modelAnd, andPos, atGate, left, right] using andOp
    rw [left] at hu
    rw [right] at hv
    exact only w lo (by omega) lift same u (preserved _ ▸ hu) v (preserved _ ▸ hv))
  change 64 ≤ D.gates.length at bound
  change 64 ≤ C.gates.length
  rwa [len] at bound

theorem dormantDirtyLower (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    (j : ℕ) (valid : j < C.gates.length) (andModel : modelAnd 26 C.gates (27+j) = true)
    (only : ∀ w, 27 ≤ w → w < 27 + C.gates.length → modelAnd 26 C.gates w = true → w ≠ 27+j →
      ∀ u ∈ leaves 26 C.gates (firstWire 26 C.gates w),
      ∀ v ∈ leaves 26 C.gates (secondWire 26 C.gates w), wireIncident u v)
    (context : PlaneSet → Bool)
    (decomp : ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) =
      (offValue C (26+j) X Y || (wireValue C (26+j) X Y && context X)))
    (dormant : ∀ p : Fin 13, context {p} = false) : 64 ≤ C.size := by
  refine replacementLeafBound C ao computes j valid silent (Or.inr rfl) (by decide) (by simp [silent])
    only (disableLeaves C 26 j valid andModel) ?_ ?_
  · intro p l incident
    change (disable C j).eval (incidenceInput {p} {l}) = true
    rw [disableEval]
    have h := decomp {p} {l}
    rw [computes, dormant, Bool.and_false, Bool.or_false] at h
    rw [← h]
    simp [incidenceFun, incident]
  · dsimp only
    intro on
    have atGate : gateAtPos 26 (replaceGate C j silent).gates (27+j) = silent := by
      simpa only [replaceGate, gateAtPos, Nat.add_sub_cancel_left] using
        (getDSetSame C.gates silent (⟨GateOp.or, []⟩ : Gate) valid)
    simp only [modelAnd, andPos, atGate] at on
    simp [silent] at on

#print axioms disableLeaves
#print axioms dormantDirtyLower

end PG3SilentGate

namespace PG3OnePointGate

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_19026_clean PEqualNP.Outside.L_meta_19026_context
open PEqualNP.Outside.L_meta_5869 (opndBound val val_ofFn)
open PG3RawLineContext PG3SilentGate

private theorem originalOutput (C : Circuit) (j : ℕ) (context : PlaneSet → Bool)
    (override : ∀ X Y : PlaneSet, ∀ z : Bool,
      (overrideWires (26+j) z (incidenceInput X Y) C.gates).getD C.output false =
        (offValue C (26+j) X Y || (z && context X))) (X Y : PlaneSet) :
    C.eval (incidenceInput X Y) = (offValue C (26+j) X Y || (wireValue C (26+j) X Y && context X)) := by
  have eq := override X Y (wireValue C (26+j) X Y)
  change (overrideWires (26+j) ((C.wires (incidenceInput X Y)).getD (26+j) false)
    (incidenceInput X Y) C.gates).getD C.output false = _ at eq
  rwa [overrideWithOriginalValue] at eq

theorem singlePointDirtyLower (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    (j : ℕ) (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    (andModel : modelAnd 26 C.gates (27+j) = true)
    (only : ∀ w, 27 ≤ w → w < 27 + C.gates.length → modelAnd 26 C.gates w = true → w ≠ 27+j →
      ∀ u ∈ leaves 26 C.gates (firstWire 26 C.gates w),
      ∀ v ∈ leaves 26 C.gates (secondWire 26 C.gates w), wireIncident u v)
    (rawIsLine : ∀ b : Fin 2, ∀ u ∈ leaves 26 C.gates (opnd C j b + 1),
      ∃ l : Fin 13, u = Fin.natAdd 13 l)
    (context : PlaneSet → Bool)
    (override : ∀ X Y : PlaneSet, ∀ z : Bool,
      (overrideWires (26+j) z (incidenceInput X Y) C.gates).getD C.output false =
        (offValue C (26+j) X Y || (z && context X)))
    (p : Fin 13) (active : context {p} = true) (unique : ∀ q : Fin 13, context {q} = true → q = p) : 64 ≤ C.size := by
  have original := originalOutput C j context override
  obtain ⟨b, safe⟩ := safeOperandAtPoints C ao computes valid andOp original {p} active
  let w := opnd C j b
  let point : Fin 26 := Fin.castAdd 13 p
  let gate : Gate := ⟨GateOp.and, [point.val, w]⟩
  let D := replaceGate C j gate
  have pointBefore : point.val < 26+j := by have := point.isLt; omega
  have wireBefore : w < 26+j := opndBound ao valid b
  have earlier : ∀ u ∈ gate.inputs, u < 26+j := by
    intro u hu
    simp only [gate, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact pointBefore
    · exact wireBefore
  have different : point.val ≠ w := by
    intro same
    have containsPoint : point ∈ leaves 26 C.gates (w+1) := by
      rw [← same, leaves_input _ _ _ point.isLt]
      exact Finset.mem_singleton_self _
    obtain ⟨l, e⟩ := rawIsLine b point containsPoint
    have vals := congrArg Fin.val e
    simp [point] at vals
    have := p.isLt
    omega
  have atGate : gateAtPos 26 D.gates (27+j) = gate := by
    simpa only [D, replaceGate, gateAtPos, Nat.add_sub_cancel_left] using
      (getDSetSame C.gates gate (⟨GateOp.or, []⟩ : Gate) valid)
  have targetIndex : 27+j-1 = 26+j := by omega
  have oneInput : firstWire 26 D.gates (27+j) = point.val+1 := by
    rw [firstWire, atGate, targetIndex]
    change clampWire (26+j) point.val = point.val+1
    simp [clampWire, pointBefore]
  have otherInput : secondWire 26 D.gates (27+j) = w+1 := by
    rw [secondWire, atGate, targetIndex]
    change clampWire (26+j) w = w+1
    simp [clampWire, wireBefore]
  have newAnd : modelAnd 26 D.gates (27+j) = true := by
    simp only [modelAnd, andPos, atGate, oneInput, otherInput, gate, Bool.true_and, decide_eq_true_eq]
    omega
  have preserved : ∀ u, leaves 26 D.gates u = leaves 26 C.gates u := by
    apply replaceLeaves C 26 j gate
    change leaves 26 D.gates (27+j) = leaves 26 C.gates (27+j)
    rw [leaves_gate 26 D.gates (27+j) (by omega), leaves_gate 26 C.gates (27+j) (by omega), newAnd, andModel]
    simp only [ite_true]
  have oldMono : Monotone2 C := fun g hg => ⟨ao.1 g hg, (ao.2.2 g hg).le⟩
  have ops : binaryOps C.gates := oldMono
  have noConst : ∀ g ∈ C.gates, g.op = GateOp.and → g.inputs ≠ [] := by
    intro g hg _ empty
    have length := ao.2.2 g hg
    simp [empty] at length
  have newEdges : ∀ q l : Fin 13, q ∈ singerLines3 l → D.eval (incidenceInput {q} {l}) = true := by
    intro q l incident
    have prior : C.eval (incidenceInput {q} {l}) = true := by
      rw [computes]
      simp [incidenceFun, incident]
    rw [original, Bool.or_eq_true_iff, Bool.and_eq_true_iff] at prior
    change (replaceGate C j gate).eval (incidenceInput {q} {l}) = true
    rw [replaceGateEval C j gate valid earlier, override, Bool.or_eq_true_iff]
    rcases prior with accepted | ⟨signal, on⟩
    · exact Or.inl accepted
    · have eq := unique q on
      subst q
      have selected := (signalOperands C ao valid andOp {p} {l}).mp signal b
      have inputOn : wireValue C point.val {p} {l} = true := by
        change val C (incidenceInput {p} {l}) point.val = true
        rw [← incidenceBits_eq, val_ofFn]
        exact (incidenceBits_point {p} {l} p).trans (by simp)
      right
      refine Bool.and_eq_true_iff.mpr ⟨?_, on⟩
      simp [gate, GateOp.eval, inputOn, show wireValue C w {p} {l} = true from selected]
  have cleaned : modelAnd 26 D.gates (27+j) = true →
      ∀ u ∈ leaves 26 D.gates (firstWire 26 D.gates (27+j)),
      ∀ v ∈ leaves 26 D.gates (secondWire 26 D.gates (27+j)), wireIncident u v := by
    intro _ u hu v hv
    rw [oneInput, preserved, leaves_input _ _ _ point.isLt, Finset.mem_singleton] at hu
    rw [otherInput, preserved] at hv
    obtain ⟨l, eq⟩ := rawIsLine b v hv
    subst v
    have lOn := leaves_accept C.gates ops noConst (w+1) (by omega) _ hv
    have bigger : ∀ z : Fin 26, singletonBits (Fin.natAdd 13 l) z = true → incidenceBits {p} {l} z = true := by
      intro z hz
      have same : z = Fin.natAdd 13 l := by simpa [singletonBits] using hz
      subst z
      rw [incidenceBits_line]
      simp
    have value : val C (incidenceInput {p} {l}) w = true := by
      rw [← incidenceBits_eq]
      exact PEqualNP.Outside.L_meta_19006.Helpers.wires_mono C oldMono _ _ bigger w lOn
    have incident : p ∈ singerLines3 l := by
      by_contra miss
      have rejected : incidenceFun singerLines3 {p} {l} = false := by simp [incidenceFun, miss]
      exact Bool.false_ne_true ((safe {l} rejected).symm.trans value)
    exact ⟨p, l, incident, Or.inl ⟨hu, rfl⟩⟩
  exact replacementLeafBound C ao computes j valid gate (Or.inl rfl) (by simp [gate]) (by simp [gate])
    only preserved newEdges cleaned

#print axioms singlePointDirtyLower

theorem sharedLineLeavesLower (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    (j : ℕ) (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    (andModel : modelAnd 26 C.gates (27+j) = true)
    (only : ∀ w, 27 ≤ w → w < 27 + C.gates.length → modelAnd 26 C.gates w = true → w ≠ 27+j →
      ∀ u ∈ leaves 26 C.gates (firstWire 26 C.gates w),
      ∀ v ∈ leaves 26 C.gates (secondWire 26 C.gates w), wireIncident u v)
    (rawIsLine : ∀ b : Fin 2, ∀ u ∈ leaves 26 C.gates (opnd C j b + 1),
      ∃ l : Fin 13, u = Fin.natAdd 13 l)
    (degree : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2)
    (shared : 2 ≤ (rawLineSupport C (opnd C j 0) ∩ rawLineSupport C (opnd C j 1)).card) : 64 ≤ C.size := by
  obtain ⟨context, override⟩ := pointOverrideDecomposition C ao degree bound
  have original := originalOutput C j context override
  let common := rawLineSupport C (opnd C j 0) ∩ rawLineSupport C (opnd C j 1)
  have few : (commonPoints common).card ≤ 1 := commonPointsAtMostOne common shared
  have belongs (p : Fin 13) (active : context {p} = true) : p ∈ commonPoints common := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro l hl
    rcases twoLineFactors C ao computes valid andOp original {p} active with left | right
    · simpa [hitsLine] using left l (Finset.mem_inter.mp hl).1
    · simpa [hitsLine] using right l (Finset.mem_inter.mp hl).2
  by_cases used : ∃ p : Fin 13, context {p} = true
  · obtain ⟨p, active⟩ := used
    apply singlePointDirtyLower C ao computes j valid andOp andModel only rawIsLine context override p active
    intro q on
    exact Finset.card_le_one.mp few q (belongs q on) p (belongs p active)
  · apply dormantDirtyLower C ao computes j valid andModel only context original
    intro p
    exact Bool.eq_false_iff.mpr fun active => used ⟨p, active⟩

#print axioms sharedLineLeavesLower

end PG3OnePointGate

namespace PG3PointOnlyGate

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.TopForm PEqualNP.Outside.L_meta_19026_clean PEqualNP.Outside.L_meta_19026_context
open PEqualNP.Outside.L_meta_5869 (opndBound val)
open PG3RawLineContext PG3SilentGate

private theorem inputAtoms : ∀ t ∈ inputTerms, t.emptyOnLines (∅ : PlaneSet) ∧ t.monotonePointAtoms := by
  intro t ht
  simp only [inputTerms, List.mem_append, List.mem_ofFn] at ht
  rcases ht with ⟨p, rfl⟩ | ⟨l, rfl⟩
  · refine ⟨trivial, ?_⟩
    intro X Y sub
    by_cases included : p ∈ X
    · simp [included, sub included]
    · simp [included]
  · exact ⟨by simp [Term.emptyOnLines], trivial⟩

theorem degreeTwoPointOnlySilent (C : Circuit) (monoCircuit : IsMonotoneCircuit C)
    (computes : ComputesIncidence singerLines3 C) {w : ℕ}
    (degree : (C.lineDegrees 26 (Finset.Ico 13 26)).getD w 0 = 2)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2)
    (onPoints : wireValue C w Finset.univ ∅ = true) :
    ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) = offValue C w X Y := by
  obtain ⟨context, mono, override⟩ := monotoneContextOfCircuit C inputTerms 26 w (Finset.Ico 13 26)
    monoCircuit (∅ : PlaneSet) inputAtoms inputDegrees degree bound
  have original (X Y : PlaneSet) : C.eval (incidenceInput X Y) =
      (offValue C w X Y || (wireValue C w X Y && context X)) := by
    let z := (C.wires (incidenceInput X Y)).getD w false
    have h := override X Y z
    rw [evalInputs, evalInputs, overrideWithOriginalValue] at h
    exact h
  have univOff : context Finset.univ = false := by
    have h := original Finset.univ ∅
    have noIncidence : incidenceFun singerLines3 Finset.univ ∅ = false := by simp [incidenceFun]
    rw [computes, noIncidence, onPoints] at h
    have rhs : (offValue C w Finset.univ ∅ || context Finset.univ) = false := by
      simpa only [Bool.true_and] using h.symm
    exact (Bool.or_eq_false_iff.mp rhs).2
  intro X Y
  have off : context X = false := by
    have order := mono (Finset.subset_univ X)
    rw [univOff] at order
    cases h : context X with
    | false => rfl
    | true =>
      rw [h] at order
      exact ((by decide : ¬ true ≤ false) order).elim
  rw [original, off, Bool.and_false, Bool.or_false]

theorem pointOnlyContextSilent (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    {j : ℕ} (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    (degree : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2)
    (onPoints : ∀ b : Fin 2, val C (incidenceInput (Finset.univ : PlaneSet) (∅ : PlaneSet)) (opnd C j b) = true) :
    ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) = offValue C (26+j) X Y := by
  exact degreeTwoPointOnlySilent C ao.1 computes degree bound
    ((signalOperands C ao valid andOp Finset.univ ∅).mpr onPoints)

theorem pointOnlyDirtyLower (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    (j : ℕ) (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    (andModel : modelAnd 26 C.gates (27+j) = true)
    (only : ∀ w, 27 ≤ w → w < 27 + C.gates.length → modelAnd 26 C.gates w = true → w ≠ 27+j →
      ∀ u ∈ leaves 26 C.gates (firstWire 26 C.gates w),
      ∀ v ∈ leaves 26 C.gates (secondWire 26 C.gates w), wireIncident u v)
    (degree : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2)
    (pointLeaves : ∀ b : Fin 2, ∃ p : Fin 13, Fin.castAdd 13 p ∈ leaves 26 C.gates (opnd C j b+1)) :
    64 ≤ C.size := by
  have ops : binaryOps C.gates := fun g hg => ⟨ao.1 g hg, (ao.2.2 g hg).le⟩
  have noConst : ∀ g ∈ C.gates, g.op = GateOp.and → g.inputs ≠ [] := by
    intro g hg _ empty
    have length := ao.2.2 g hg
    simp [empty] at length
  have onPoints (b : Fin 2) : val C (incidenceInput (Finset.univ : PlaneSet) (∅ : PlaneSet)) (opnd C j b) = true := by
    obtain ⟨p, hp⟩ := pointLeaves b
    have earlier := opndBound ao valid b
    have h := leaves_accept C.gates ops noConst (opnd C j b+1) (by omega) _ hp
    rw [← incidenceBits_eq]
    apply PEqualNP.Outside.L_meta_19006.Helpers.wires_mono C ops _ _ _ (opnd C j b) h
    intro v on
    have eq : v = Fin.castAdd 13 p := by simpa [singletonBits] using on
    subst v
    simp [incidenceBits_point]
  apply dormantDirtyLower C ao computes j valid andModel only (fun _ => false) ?_ (fun _ => rfl)
  intro X Y
  simpa using pointOnlyContextSilent C ao computes valid andOp degree bound onPoints X Y

#print axioms pointOnlyContextSilent
#print axioms pointOnlyDirtyLower

end PG3PointOnlyGate

namespace PG3SilentDegree

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_19026_clean PG3SilentGate

private theorem relatedLookup {a b : List ℕ} (rel : List.Forall₂ (· ≤ ·) a b) :
    ∀ i, a.getD i 0 ≤ b.getD i 0 := by
  induction rel with
  | nil => intro i; simp
  | cons head tail ih =>
    intro i
    cases i with
    | zero => exact head
    | succ i => exact ih i

private theorem sumLe (xs : List ℕ) {f g : ℕ → ℕ} (order : ∀ i, f i ≤ g i) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact Nat.add_le_add (order x) ih

private theorem maxLe (xs : List ℕ) {f g : ℕ → ℕ} (order : ∀ i, f i ≤ g i) :
    (xs.map f).foldr max 0 ≤ (xs.map g).foldr max 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact max_le_max (order x) ih

private theorem degreeLe (gate : Gate) {a b : List ℕ} (rel : List.Forall₂ (· ≤ ·) a b) :
    gate.lineDegree a ≤ gate.lineDegree b := by
  unfold Gate.lineDegree
  split
  · exact sumLe gate.inputs (relatedLookup rel)
  · exact maxLe gate.inputs (relatedLookup rel)

private theorem snocLe {a b : List ℕ} (rel : List.Forall₂ (· ≤ ·) a b) {u v : ℕ} (uv : u ≤ v) :
    List.Forall₂ (· ≤ ·) (a ++ [u]) (b ++ [v]) := by
  induction rel with
  | nil => exact .cons uv .nil
  | cons head _ ih => exact .cons head ih

private def appendDegree (d : List ℕ) (gate : Gate) : List ℕ := d ++ [gate.lineDegree d]

private theorem suffixLe (gs : List Gate) {a b : List ℕ} (rel : List.Forall₂ (· ≤ ·) a b) :
    List.Forall₂ (· ≤ ·) (gs.foldl appendDegree a) (gs.foldl appendDegree b) := by
  induction gs generalizing a b with
  | nil => exact rel
  | cons gate gs ih => exact ih (snocLe rel (degreeLe gate rel))

private theorem reflexive (xs : List ℕ) : List.Forall₂ (· ≤ ·) xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (Nat.le_refl x) ih

private theorem disableDegrees (gs : List Gate) (d : List ℕ) (j : ℕ) :
    List.Forall₂ (· ≤ ·) ((gs.set j silent).foldl appendDegree d) (gs.foldl appendDegree d) := by
  induction gs generalizing j d with
  | nil => exact reflexive d
  | cons gate gs ih =>
    cases j with
    | zero =>
      change List.Forall₂ (· ≤ ·) (gs.foldl appendDegree (d ++ [0]))
        (gs.foldl appendDegree (d ++ [gate.lineDegree d]))
      exact suffixLe gs (snocLe (reflexive d) (Nat.zero_le _))
    | succ j => exact ih (appendDegree d gate) j

private theorem prefixLe (gs : List Gate) (d : List ℕ) (j : ℕ) (valid : j < gs.length) (gate : Gate)
    (order : gate.lineDegree ((gs.take j).foldl appendDegree d) ≤
      (gs[j]).lineDegree ((gs.take j).foldl appendDegree d)) :
    List.Forall₂ (· ≤ ·) ((gs.set j gate).foldl appendDegree d) (gs.foldl appendDegree d) := by
  induction gs generalizing d j with
  | nil => simp at valid
  | cons old gs ih =>
    cases j with
    | zero => exact suffixLe gs (snocLe (reflexive d) order)
    | succ j => exact ih (appendDegree d old) j (by simpa using valid) order

private theorem keepDegree (gs : List Gate) (d : List ℕ) (w : ℕ) (earlier : w < d.length) :
    (gs.foldl appendDegree d).getD w 0 = d.getD w 0 := by
  induction gs generalizing d with
  | nil => rfl
  | cons gate gs ih =>
    change (gs.foldl appendDegree (d ++ [gate.lineDegree d])).getD w 0 = d.getD w 0
    rw [ih _ (by simp; omega), List.getD_append _ _ _ _ earlier]

private theorem degreeLength (gs : List Gate) (d : List ℕ) :
    (gs.foldl appendDegree d).length = d.length + gs.length := by
  induction gs generalizing d with
  | nil => simp
  | cons gate gs ih =>
    change (gs.foldl appendDegree (d ++ [gate.lineDegree d])).length = d.length + (gate :: gs).length
    simp [ih]
    omega

private theorem degreeAtGate (gs : List Gate) (d : List ℕ) (j : ℕ) (valid : j < gs.length) :
    (gs.foldl appendDegree d).getD (d.length+j) 0 = (gs[j]).lineDegree ((gs.take j).foldl appendDegree d) := by
  have split : gs = gs.take j ++ gs[j] :: gs.drop (j+1) := by
    conv_lhs => rw [← List.take_append_drop j gs]
    rw [List.drop_eq_getElem_cons valid]
  let beforeGate := (gs.take j).foldl appendDegree d
  have size : beforeGate.length = d.length+j := by simp [beforeGate, degreeLength, Nat.min_eq_left valid.le]
  conv_lhs => rw [split, List.foldl_append, List.foldl_cons]
  change ((gs.drop (j+1)).foldl appendDegree (beforeGate ++ [(gs[j]).lineDegree beforeGate])).getD (d.length+j) 0 = _
  rw [keepDegree _ _ _ (by simp [size]), ← size]
  simp [beforeGate]

def copyWire (w : ℕ) : Gate := ⟨GateOp.or, [w]⟩

private theorem fullDegreeFromPrefix (gs : List Gate) (d : List ℕ) (j w : ℕ) (valid : j ≤ gs.length)
    (earlier : w < d.length+j) :
    (gs.foldl appendDegree d).getD w 0 = ((gs.take j).foldl appendDegree d).getD w 0 := by
  conv_lhs => rw [← List.take_append_drop j gs, List.foldl_append]
  exact keepDegree _ _ _ (by simpa [degreeLength, Nat.min_eq_left valid] using earlier)

theorem copyLineDeg (C : Circuit) (n : ℕ) (marked : Finset ℕ) {j w : ℕ} (valid : j < C.gates.length)
    (earlier : w < n+j) (order : (C.lineDegrees n marked).getD w 0 ≤ (C.lineDegrees n marked).getD (n+j) 0) :
    (replaceGate C j (copyWire w)).lineDeg n marked ≤ C.lineDeg n marked := by
  let d := (List.range n).map fun i => if i ∈ marked then 1 else 0
  have size : d.length = n := by simp [d]
  have beforeGate := fullDegreeFromPrefix C.gates d j w valid.le (by simpa [size] using earlier)
  have target := degreeAtGate C.gates d j valid
  rw [size] at target
  change (C.gates.foldl appendDegree d).getD w 0 ≤ (C.gates.foldl appendDegree d).getD (n+j) 0 at order
  rw [beforeGate, target] at order
  change ((C.gates.set j (copyWire w)).foldl appendDegree d).getD C.output 0 ≤
    (C.gates.foldl appendDegree d).getD C.output 0
  exact relatedLookup (prefixLe C.gates d j valid (copyWire w) (by simpa [copyWire, Gate.lineDegree] using order)) C.output

theorem copiedWireValue (C : Circuit) (n : ℕ) {j w : ℕ} (valid : j < C.gates.length)
    (earlier : w < n+j) (x : List Bool) (len : x.length = n) :
    ((replaceGate C j (copyWire w)).wires x).getD (n+j) false =
    ((replaceGate C j (copyWire w)).wires x).getD w false := by
  have existsGate : j < (C.gates.set j (copyWire w)).length := by simpa using valid
  change (wiresFrom (C.gates.set j (copyWire w)) x).getD (n+j) false =
    (wiresFrom (C.gates.set j (copyWire w)) x).getD w false
  rw [← len, getD_wiresFrom_gate _ _ _ existsGate, len]
  simp [copyWire, GateOp.eval, earlier]

private theorem degreeOfGateInput (gate : Gate) (d : List ℕ) (w : ℕ) (member : w ∈ gate.inputs) :
    d.getD w 0 ≤ gate.lineDegree d := by
  have found : d.getD w 0 ∈ gate.inputs.map (fun i => d.getD i 0) := List.mem_map.mpr ⟨w, member, rfl⟩
  let value := d.getD w 0
  have below (xs : List ℕ) (located : value ∈ xs) : value ≤ xs.sum ∧ value ≤ xs.foldr max 0 := by
    induction xs with
    | nil => cases located
    | cons x xs ih =>
      rcases List.mem_cons.mp located with eq | tail
      · rw [eq]
        exact ⟨Nat.le_add_right _ _, le_max_left _ _⟩
      · exact ⟨(ih tail).1.trans (Nat.le_add_left _ _), (ih tail).2.trans (le_max_right _ _)⟩
  have h := below _ found
  unfold Gate.lineDegree
  split
  · exact h.1
  · exact h.2

theorem degreeOfOperand (C : Circuit) (n : ℕ) (marked : Finset ℕ) {j w : ℕ}
    (valid : j < C.gates.length) (earlier : w < n+j) (member : w ∈ C.gates[j].inputs) :
    (C.lineDegrees n marked).getD w 0 ≤ (C.lineDegrees n marked).getD (n+j) 0 := by
  let d := (List.range n).map fun i => if i ∈ marked then 1 else 0
  have size : d.length = n := by simp [d]
  have beforeGate := fullDegreeFromPrefix C.gates d j w valid.le (by simpa [size] using earlier)
  have target := degreeAtGate C.gates d j valid
  rw [size] at target
  change (C.gates.foldl appendDegree d).getD w 0 ≤ (C.gates.foldl appendDegree d).getD (n+j) 0
  rw [beforeGate, target]
  exact degreeOfGateInput _ _ w member

theorem degreeWithEarlierOperands (C : Circuit) (n : ℕ) (marked : Finset ℕ) {j : ℕ}
    (valid : j < C.gates.length) (earlier : ∀ w ∈ C.gates[j].inputs, w < n+j) :
    (C.lineDegrees n marked).getD (n+j) 0 = C.gates[j].lineDegree (C.lineDegrees n marked) := by
  let initial := (List.range n).map fun i => if i ∈ marked then 1 else 0
  have size : initial.length = n := by simp [initial]
  let beforeGate := (C.gates.take j).foldl appendDegree initial
  have target := degreeAtGate C.gates initial j valid
  rw [size] at target
  change (C.lineDegrees n marked).getD (n+j) 0 = C.gates[j].lineDegree (C.gates.foldl appendDegree initial)
  rw [show (C.lineDegrees n marked).getD (n+j) 0 = C.gates[j].lineDegree beforeGate from target]
  have values : (C.gates[j].inputs.map fun w => beforeGate.getD w 0) =
      C.gates[j].inputs.map (fun w => (C.gates.foldl appendDegree initial).getD w 0) := by
    apply List.map_congr_left
    intro w member
    exact (fullDegreeFromPrefix C.gates initial j w valid.le (by simpa [size] using earlier w member)).symm
  simp only [Gate.lineDegree, values]

theorem degreeOfRawInput (C : Circuit) (n : ℕ) (marked : Finset ℕ) {w : ℕ} (before : w < n) :
    (C.lineDegrees n marked).getD w 0 = if w ∈ marked then 1 else 0 := by
  change (C.gates.foldl appendDegree ((List.range n).map fun i => if i ∈ marked then 1 else 0)).getD w 0 = _
  rw [keepDegree _ _ _ (by simpa using before), List.getD_eq_getElem _ _ (by simpa using before)]
  simp

theorem prefixLineDegree (C : Circuit) (n : ℕ) (marked : Finset ℕ) (j w : ℕ)
    (valid : j ≤ C.gates.length) (earlier : w < n+j) :
    (⟨C.gates.take j, w⟩ : Circuit).lineDeg n marked = (C.lineDegrees n marked).getD w 0 := by
  let initial := (List.range n).map fun i => if i ∈ marked then 1 else 0
  have size : initial.length = n := by simp [initial]
  exact (fullDegreeFromPrefix C.gates initial j w valid (by rwa [size])).symm

theorem replaceDegreeBound (C : Circuit) (n : ℕ) (marked : Finset ℕ) {j : ℕ}
    (valid : j < C.gates.length) (gate : Gate)
    (earlier : ∀ w ∈ gate.inputs, w < n+j)
    (order : gate.lineDegree (C.lineDegrees n marked) ≤ (C.lineDegrees n marked).getD (n+j) 0) :
    (replaceGate C j gate).lineDeg n marked ≤ C.lineDeg n marked := by
  let init := (List.range n).map fun i => if i ∈ marked then 1 else 0
  let beforeGate := (C.gates.take j).foldl appendDegree init
  have size : init.length = n := by simp [init]
  have operands : (gate.inputs.map fun w => beforeGate.getD w 0) =
      gate.inputs.map (fun w => (C.lineDegrees n marked).getD w 0) := by
    apply List.map_congr_left
    intro w mem
    exact (fullDegreeFromPrefix C.gates init j w valid.le (by simpa [size] using earlier w mem)).symm
  have old : (C.lineDegrees n marked).getD (n+j) 0 = C.gates[j].lineDegree beforeGate := by
    change (C.gates.foldl appendDegree init).getD (n+j) 0 = C.gates[j].lineDegree beforeGate
    have target := degreeAtGate C.gates init j valid
    rw [size] at target
    exact target
  have new : gate.lineDegree beforeGate ≤ C.gates[j].lineDegree beforeGate := by
    rw [← old]
    simpa only [Gate.lineDegree, operands] using order
  exact relatedLookup (prefixLe C.gates init j valid gate new) C.output

def pointDisjunction (p q : Fin 13) : Gate := ⟨GateOp.or, [p.val, q.val]⟩

theorem replaceWithPointDisjunctionDegree (C : Circuit) {j : ℕ} (valid : j < C.gates.length) (p q : Fin 13) :
    (replaceGate C j (pointDisjunction p q)).lineDeg 26 (Finset.Ico 13 26) ≤
      C.lineDeg 26 (Finset.Ico 13 26) := by
  let init := (List.range 26).map fun i => if i ∈ Finset.Ico 13 26 then 1 else 0
  have size : init.length = 26 := by simp [init]
  have wireZero (r : Fin 13) : ((C.gates.take j).foldl appendDegree init).getD r.val 0 = 0 := by
    have earlier := fullDegreeFromPrefix C.gates init j r.val valid.le (by rw [size]; have := r.isLt; omega)
    rw [← earlier]
    change (C.lineDegrees 26 (Finset.Ico 13 26)).getD r.val 0 = 0
    rw [degreeOfRawInput C 26 (Finset.Ico 13 26) (by have := r.isLt; omega)]
    apply ite_eq_right
    intro member
    exact (Nat.not_le_of_lt r.isLt) (Finset.mem_Ico.mp member).1
  have zero : (pointDisjunction p q).lineDegree ((C.gates.take j).foldl appendDegree init) = 0 := by
    have different : GateOp.or ≠ GateOp.and := by intro h; cases h
    unfold pointDisjunction Gate.lineDegree
    simp only [different, ite_false, List.map_cons, List.map_nil,
      List.foldr_cons, List.foldr_nil, wireZero, max_self]
  exact relatedLookup (prefixLe C.gates init j valid (pointDisjunction p q) (by rw [zero]; omega)) C.output

theorem disableLineDeg (C : Circuit) (n : ℕ) (marked : Finset ℕ) (j : ℕ) :
    (disable C j).lineDeg n marked ≤ C.lineDeg n marked :=
  relatedLookup (disableDegrees C.gates _ j) C.output

theorem replaceMonotone2 (C : Circuit) (mono : Monotone2 C) (j : ℕ) (newGate : Gate)
    (operation : newGate.op = GateOp.and ∨ newGate.op = GateOp.or) (binary : newGate.inputs.length ≤ 2) :
    Monotone2 (replaceGate C j newGate) := by
  intro gate member
  change gate ∈ C.gates.set j newGate at member
  obtain ⟨i, bound, eq⟩ := List.getElem_of_mem member
  by_cases atTarget : i = j
  · subst i
    simp at eq
    subst gate
    exact ⟨operation, binary⟩
  · rw [List.getElem_set_of_ne (Ne.symm atTarget)] at eq
    subst gate
    exact mono _ (List.getElem_mem (by simpa using bound))

theorem disableMonotone2 (C : Circuit) (mono : Monotone2 C) (j : ℕ) : Monotone2 (disable C j) :=
  replaceMonotone2 C mono j silent (Or.inr rfl) (by decide)

theorem disabledWire (C : Circuit) (n j : ℕ) (valid : j < C.gates.length) (x : List Bool) (len : x.length = n) :
    ((disable C j).wires x).getD (n+j) false = false := by
  have existsGate : j < (C.gates.set j silent).length := by simpa using valid
  change (wiresFrom (C.gates.set j silent) x).getD (n+j) false = false
  rw [← len, getD_wiresFrom_gate _ _ _ existsGate]
  simp [silent, GateOp.eval]

#print axioms disableLineDeg
#print axioms disabledWire

end PG3SilentDegree

namespace PG3AndCount

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Outside.L_meta_5869 (gateAt_eq)
open PG3SilentGate PG3SilentDegree

def isAnd (gate : Gate) : Bool :=
  match gate.op with
  | .and => true
  | _ => false

def andCount (C : Circuit) : ℕ := (C.gates.filter isAnd).length

private theorem replaceAndInList (gs : List Gate) (j : ℕ) (valid : j < gs.length) (gate : Gate)
    (before : isAnd gs[j] = true) (after : isAnd gate = false) :
    ((gs.set j gate).filter isAnd).length + 1 = (gs.filter isAnd).length := by
  induction gs generalizing j with
  | nil => simp at valid
  | cons g gs ih =>
    cases j with
    | zero =>
      have head : isAnd g = true := before
      simp [head, after]
    | succ j =>
      have tailValid : j < gs.length := by simpa using valid
      have tail : isAnd gs[j] = true := before
      have equality := ih j tailValid tail
      cases head : isAnd g <;> simp [head, equality]

theorem pointDisjunctionLosesAnAnd (C : Circuit) {j : ℕ} (valid : j < C.gates.length)
    (op : (gateAt C j).op = GateOp.and) (p q : Fin 13) :
    andCount (replaceGate C j (pointDisjunction p q)) < andCount C := by
  have old : isAnd C.gates[j] = true := by
    rw [← gateAt_eq valid]
    simp [isAnd, op]
  have equal := replaceAndInList C.gates j valid (pointDisjunction p q) old rfl
  change ((C.gates.set j (pointDisjunction p q)).filter isAnd).length < (C.gates.filter isAnd).length
  omega

#print axioms pointDisjunctionLosesAnAnd

end PG3AndCount

open PG3RawLineContext PG3SilentGate PG3SilentDegree PG3AndCount
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.TopForm

set_option maxHeartbeats 1000000 in
theorem PG3Minimal.lowerWithoutRedundantOrAliasGates
    (degreeOne :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        PEqualNP.GenericRejection.RightOnIncidentPairs PEqualNP.HeptadCover.singerLines3 x1 →
        (∀ (x4 : Finset (Fin (13 : ℕ))),
          PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x4 →
          x1.eval (PEqualNP.GenericRejection.incidenceInput x4 (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 x4)) = Bool.false) →
        PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x1 (1 : ℕ) →
        (64 : ℕ) ≤ x1.size)
    (exactTwoAO2 :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 →
        (∀ g ∈ x1.gates, g.inputs.Nodup) →
        PEqualNP.GenericRejection.ComputesIncidence PEqualNP.HeptadCover.singerLines3 x1 →
        x1.lineDeg (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) = (2 : ℕ) →
        x1.output + (1 : ℕ) = (26 : ℕ) + x1.size →
        (∀ j < x1.gates.length, ¬ ∀ X Y : PlaneSet,
          x1.eval (incidenceInput X Y) = offValue x1 (26+j) X Y) →
        (∀ j < x1.gates.length, ∀ w < 26+j,
          (x1.lineDegrees 26 (Finset.Ico 13 26)).getD w 0 ≤
            (x1.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 →
          ¬ ∀ X Y : PlaneSet, x1.eval (incidenceInput X Y) =
            (replaceGate x1 j (copyWire w)).eval (incidenceInput X Y)) →
        (∀ D : Circuit, D.size < x1.size → Monotone2 D → ComputesIncidence singerLines3 D →
          HasLineDegree 26 (Finset.Ico 13 26) D 2 → 64 ≤ D.size) →
        (∀ D : Circuit, D.size = x1.size → andCount D < andCount x1 → Monotone2 D →
          ComputesIncidence singerLines3 D → HasLineDegree 26 (Finset.Ico 13 26) D 2 → 64 ≤ D.size) →
        (64 : ℕ) ≤ x1.size) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
      PEqualNP.MetaComplexity.Monotone2 x1 →
      PEqualNP.GenericRejection.ComputesIncidence PEqualNP.HeptadCover.singerLines3 x1 →
      PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x1 (2 : ℕ) →
      (64 : ℕ) ≤ x1.size := by
  let run {α : Type} (step : List α → Gate → α) (gs : List Gate) (init : List α) : List α :=
    gs.foldl (fun acc g => acc ++ [step acc g]) init
  let evalStep (w : List Bool) (g : Gate) : Bool :=
    g.op.eval (g.inputs.map fun i => w.getD i false)
  let degStep (d : List ℕ) (g : Gate) : ℕ :=
    g.lineDegree d
  let degInit : List ℕ :=
    (List.range 26).map fun i => if i ∈ Finset.Ico 13 26 then 1 else 0
  have list_split_at : ∀ {α : Type} (l : List α) (j : ℕ) (hj : j < l.length),
      l = l.take j ++ l[j] :: l.drop (j + 1) := by
    intro α l j
    induction j generalizing l with
    | zero =>
      intro hj
      cases l with
      | nil => simp at hj
      | cons a t => simp
    | succ j ih =>
      intro hj
      cases l with
      | nil => simp at hj
      | cons a t =>
        simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
        congr 1
        exact ih t (by simp at hj; omega)
  have run_length : ∀ {α : Type} (step : List α → Gate → α) (gs : List Gate) (init : List α),
      (run step gs init).length = init.length + gs.length := by
    intro α step gs
    induction gs with
    | nil =>
      intro init
      simp [run]
    | cons g gs ih =>
      intro init
      simp only [run, List.foldl_cons, List.length_cons]
      rw [show (gs.foldl (fun acc g => acc ++ [step acc g]) (init ++ [step init g])).length =
        (run step gs (init ++ [step init g])).length from rfl, ih, List.length_append, List.length_singleton]
      omega
  have run_prefix : ∀ {α : Type} (step : List α → Gate → α) (gs : List Gate) (init : List α),
      ∃ t, run step gs init = init ++ t := by
    intro α step gs
    induction gs with
    | nil =>
      intro init
      exact ⟨[], by simp [run]⟩
    | cons g gs ih =>
      intro init
      obtain ⟨t, ht⟩ := ih (init ++ [step init g])
      refine ⟨step init g :: t, ?_⟩
      simpa [run, List.foldl_cons, List.append_assoc] using ht
  have run_getD_lt : ∀ {α : Type} (d : α) (step : List α → Gate → α) (gs : List Gate)
      (init : List α) (i : ℕ), i < init.length →
      (run step gs init).getD i d = init.getD i d := by
    intro α d step gs init i hi
    obtain ⟨t, ht⟩ := run_prefix step gs init
    rw [ht]
    exact List.getD_append init t d i hi
  have run_append : ∀ {α : Type} (step : List α → Gate → α) (gs1 gs2 : List Gate) (init : List α),
      run step (gs1 ++ gs2) init = run step gs2 (run step gs1 init) := by
    intro α step gs1 gs2 init
    simp [run, List.foldl_append]
  have wires_eq : ∀ (C : Circuit) (x : List Bool), C.wires x = run evalStep C.gates x := by
    intro C x
    rfl
  have lineDegrees_eq : ∀ (C : Circuit),
      C.lineDegrees 26 (Finset.Ico 13 26) = run degStep C.gates degInit := by
    intro C
    rfl
  have degInit_length : degInit.length = 26 := by
    simp [degInit]
  have degInit_getD_le : ∀ i : ℕ, degInit.getD i 0 ≤ 1 := by
    intro i
    by_cases hi : i < 26
    · simp [degInit, hi]
      split_ifs <;> omega
    · rw [List.getD_eq_default]
      · omega
      · simp [degInit]; omega
  have sum_map_le : ∀ {α : Type} (l : List α) (f g : α → ℕ),
      (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum := by
    intro α l f g hfg
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha : f a ≤ g a := hfg a List.mem_cons_self
      have hl : (l.map f).sum ≤ (l.map g).sum := ih (fun x hx => hfg x (List.mem_cons_of_mem a hx))
      omega
  have sum_filter_le : ∀ {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ),
      ((l.filter p).map f).sum ≤ (l.map f).sum := by
    intro α l p f
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons]
      cases hp : p a
      · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
        omega
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]
        omega
  have max_map_le : ∀ {α : Type} (l : List α) (f g : α → ℕ),
      (∀ a ∈ l, f a ≤ g a) → (l.map f).foldr max 0 ≤ (l.map g).foldr max 0 := by
    intro α l f g hfg
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      have ha : f a ≤ g a := hfg a List.mem_cons_self
      have hl : (l.map f).foldr max 0 ≤ (l.map g).foldr max 0 :=
        ih (fun x hx => hfg x (List.mem_cons_of_mem a hx))
      exact Nat.max_le.mpr ⟨le_trans ha (Nat.le_max_left _ _), le_trans hl (Nat.le_max_right _ _)⟩
  have max_filter_le : ∀ {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ),
      ((l.filter p).map f).foldr max 0 ≤ (l.map f).foldr max 0 := by
    intro α l p f
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons]
      cases hp : p a
      · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.foldr_cons]
        exact le_trans ih (Nat.le_max_right _ _)
      · simp only [↓reduceIte, List.map_cons, List.foldr_cons]
        exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, le_trans ih (Nat.le_max_right _ _)⟩
  have all_eq_false_of_mem : ∀ (l : List Bool), false ∈ l → l.all id = false := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons a l ih =>
      simp only [List.mem_cons] at hl
      rcases hl with rfl | hl
      · simp
      · simp [ih hl]
  have any_eq_true_of_mem : ∀ (l : List Bool), true ∈ l → l.any id = true := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons a l ih =>
      simp only [List.mem_cons] at hl
      rcases hl with rfl | hl
      · simp
      · simp [ih hl]
  have all_filter_eq : ∀ {α : Type} (l : List α) (p : α → Bool) (f : α → Bool),
      (∀ a ∈ l, p a = false → f a = true) →
      ((l.filter p).map f).all id = (l.map f).all id := by
    intro α l p f htrue
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons]
      have ihl := ih (fun x hx hpx => htrue x (List.mem_cons_of_mem a hx) hpx)
      cases hp : p a
      · have ha : f a = true := htrue a List.mem_cons_self hp
        simp [ha, ihl]
      · simp [ihl]
  have any_filter_eq : ∀ {α : Type} (l : List α) (p : α → Bool) (f : α → Bool),
      (∀ a ∈ l, p a = false → f a = false) →
      ((l.filter p).map f).any id = (l.map f).any id := by
    intro α l p f hfalse
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons]
      have ihl := ih (fun x hx hpx => hfalse x (List.mem_cons_of_mem a hx) hpx)
      cases hp : p a
      · have ha : f a = false := hfalse a List.mem_cons_self hp
        simp [ha, ihl]
      · simp [ihl]
  have ld_and : ∀ (inputs : List ℕ) (d : List ℕ),
      (Gate.mk GateOp.and inputs).lineDegree d = (inputs.map fun i => d.getD i 0).sum := by
    intro inputs d
    rfl
  have ld_or : ∀ (inputs : List ℕ) (d : List ℕ),
      (Gate.mk GateOp.or inputs).lineDegree d = (inputs.map fun i => d.getD i 0).foldr max 0 := by
    intro inputs d
    rfl
  have inc_len : ∀ (X Y : Finset (Fin 13)), (incidenceInput X Y).length = 26 := by
    intro X Y
    unfold incidenceInput
    simp
  have not_const : ∀ (C : Circuit), ComputesIncidence singerLines3 C → ∀ b : Bool,
      ¬ (∀ X Y : Finset (Fin 13), C.eval (incidenceInput X Y) = b) := by
    intro C hc b hconst
    have h0 : C.eval (incidenceInput (∅ : Finset (Fin 13)) (∅ : Finset (Fin 13))) = false := by
      rw [hc]
      unfold incidenceFun
      simp
    have h1 : C.eval (incidenceInput ({(0 : Fin 13)} : Finset (Fin 13)) ({(0 : Fin 13)} : Finset (Fin 13))) = true := by
      rw [hc]
      unfold incidenceFun
      apply decide_eq_true
      refine ⟨0, Finset.mem_singleton_self 0, 0, Finset.mem_singleton_self 0, ?_⟩
      decide
    have hb0 := hconst ∅ ∅
    have hb1 := hconst {0} {0}
    rw [h0] at hb0
    rw [h1] at hb1
    cases b <;> simp_all
  have from_deg1 : ∀ (C : Circuit), Monotone2 C → ComputesIncidence singerLines3 C →
      HasLineDegree 26 (Finset.Ico 13 26) C 1 → 64 ≤ C.size := by
    intro C hm hc hd
    refine degreeOne C hm ?_ ?_ hd
    · intro l p hp
      rw [hc {p} {l}]
      unfold incidenceFun
      apply decide_eq_true
      exact ⟨p, Finset.mem_singleton_self p, l, Finset.mem_singleton_self l, hp⟩
    · intro Q _
      rw [hc Q (missLines singerLines3 Q)]
      unfold incidenceFun
      apply decide_eq_false
      rintro ⟨p, hp, l, hl, hpl⟩
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp hl).2 hpl hp
  have eval_and : ∀ (w : List Bool) (ins : List ℕ),
      evalStep w ⟨GateOp.and, ins⟩ = (ins.map fun i => w.getD i false).all id := fun _ _ => rfl
  have eval_or : ∀ (w : List Bool) (ins : List ℕ),
      evalStep w ⟨GateOp.or, ins⟩ = (ins.map fun i => w.getD i false).any id := fun _ _ => rfl
  have gate_eq : ∀ (g : Gate) (op : GateOp) (ins : List ℕ),
      g.op = op → g.inputs = ins → g = ⟨op, ins⟩ := by
    rintro ⟨_, _⟩ _ _ rfl rfl
    rfl
  have delConst : ∀ (C : Circuit), Monotone2 C → ComputesIncidence singerLines3 C →
      ∀ (j : ℕ), j < C.gates.length → ∀ (b0 : Bool),
      (∀ x : List Bool, x.length = 26 → (C.wires x).getD (26 + j) false = b0) →
      ∃ C' : Circuit, C'.size < C.size ∧ Monotone2 C' ∧ ComputesIncidence singerLines3 C' ∧
        C'.lineDeg 26 (Finset.Ico 13 26) ≤ C.lineDeg 26 (Finset.Ico 13 26) := by
    intro C hm hc j hj b0 hconst
    let w0 : ℕ := 26 + j
    let shift : ℕ → ℕ := fun w => if w < w0 then w else w - 1
    have shift_lt : ∀ w, w < w0 → shift w = w := fun w hw => by dsimp only [shift]; split_ifs; rfl
    have shift_gt : ∀ w, ¬ w < w0 → shift w = w - 1 := fun w hw => by dsimp only [shift]; split_ifs; rfl
    let rwConst (b : Bool) (g : Gate) : Gate :=
      GateOp.casesOn g.op
        (Bool.casesOn b
          (if w0 ∈ g.inputs then ⟨GateOp.or, []⟩
           else ⟨GateOp.and, g.inputs.map shift⟩)
          ⟨GateOp.and, (g.inputs.filter fun w => decide (w ≠ w0)).map shift⟩)
        (Bool.casesOn b
          ⟨GateOp.or, (g.inputs.filter fun w => decide (w ≠ w0)).map shift⟩
          (if w0 ∈ g.inputs then ⟨GateOp.and, []⟩
           else ⟨GateOp.or, g.inputs.map shift⟩))
        ⟨GateOp.not, g.inputs.map shift⟩
        (fun m => ⟨GateOp.mod m, g.inputs.map shift⟩)
        ⟨GateOp.maj, g.inputs.map shift⟩
    let pre := C.gates.take j
    let post := C.gates.drop (j + 1)
    let C' : Circuit := ⟨pre ++ post.map (rwConst b0), shift C.output⟩
    have hsplit : C.gates = pre ++ C.gates[j] :: post := list_split_at C.gates j hj
    have hlen_pre : pre.length = j := List.length_take_of_le (Nat.le_of_lt hj)
    have hpost_op : ∀ g ∈ post, g.op = GateOp.and ∨ g.op = GateOp.or := by
      intro g hg
      simpa using (hm g (List.mem_of_mem_drop hg)).1
    have hC'_size : C'.size < C.size := by
      show (pre ++ post.map (rwConst b0)).length < C.gates.length
      rw [hsplit]
      simp [List.length_append, List.length_map]
    have hC'_mono : Monotone2 C' := by
      intro g hg
      simp only [C', List.mem_append, List.mem_map] at hg
      rcases hg with hg | ⟨g0, hg0, rfl⟩
      · exact hm g (List.mem_of_mem_take hg)
      · have hg0_in : g0 ∈ C.gates := List.mem_of_mem_drop hg0
        have hm0 := hm g0 hg0_in
        have hop : g0.op = GateOp.and ∨ g0.op = GateOp.or := by simpa using hm0.1
        have hlen0 : g0.inputs.length ≤ 2 := hm0.2
        rcases hop with hop | hop <;> cases hb0 : b0
        · dsimp only [rwConst]; rw [hop]
          split_ifs
          · exact ⟨by simp, by simp⟩
          · exact ⟨by simp, by simpa using hlen0⟩
        · dsimp only [rwConst]; rw [hop]
          exact ⟨by simp, le_trans (by simp [List.length_filter_le]) hlen0⟩
        · dsimp only [rwConst]; rw [hop]
          exact ⟨by simp, le_trans (by simp [List.length_filter_le]) hlen0⟩
        · dsimp only [rwConst]; rw [hop]
          split_ifs
          · exact ⟨by simp, by simp⟩
          · exact ⟨by simp, by simpa using hlen0⟩
    have hOutNe : C.output ≠ w0 := by
      intro heq
      apply not_const C hc b0
      intro X Y
      change (C.wires (incidenceInput X Y)).getD C.output false = b0
      rw [heq]
      exact hconst (incidenceInput X Y) (inc_len X Y)
    have hC'_eval : ComputesIncidence singerLines3 C' := by
      intro X Y
      rw [← hc X Y]
      let x := incidenceInput X Y
      have hxlen : x.length = 26 := inc_len X Y
      let accPre := run evalStep pre x
      have haccPre_len : accPre.length = w0 := by
        dsimp [accPre]
        rw [run_length, hxlen, hlen_pre]
      let accMid := run evalStep (pre ++ [C.gates[j]]) x
      have haccMid_eq : accMid = accPre ++ [evalStep accPre C.gates[j]] := by
        dsimp [accMid, accPre]
        rw [run_append]
        rfl
      have haccMid_len : accMid.length = accPre.length + 1 := by
        rw [haccMid_eq, List.length_append, List.length_singleton]
      have hw0_lt_mid : w0 < accMid.length := by omega
      have h_full_wires : C.wires x = run evalStep post accMid := by
        rw [wires_eq, hsplit]
        rw [show pre ++ C.gates[j] :: post = (pre ++ [C.gates[j]]) ++ post by simp [List.append_assoc]]
        rw [run_append]
      have h_C'_wires : C'.wires x = run evalStep (post.map (rwConst b0)) accPre := by
        rw [wires_eq]
        change run evalStep (pre ++ post.map (rwConst b0)) x = _
        rw [run_append]
      have haccMid_w0 : accMid.getD w0 false = b0 := by
        have h1 : (C.wires x).getD w0 false = accMid.getD w0 false := by
          rw [h_full_wires]
          exact run_getD_lt false evalStep post accMid w0 hw0_lt_mid
        rw [← h1]
        exact hconst x hxlen
      have h_init_rel : ∀ w, w ≠ w0 → accPre.getD (shift w) false = accMid.getD w false := by
        intro w hwne
        by_cases hlt : w < w0
        · rw [shift_lt w hlt, haccMid_eq]
          exact (List.getD_append accPre [evalStep accPre C.gates[j]] false w (by omega)).symm
        · have hgt : w0 < w := by omega
          rw [shift_gt w hlt, List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      have h_tail : ∀ (gs : List Gate),
          (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
          ∀ (acc acc' : List Bool),
          acc.length = acc'.length + 1 →
          w0 < acc.length →
          acc.getD w0 false = b0 →
          (∀ w, w ≠ w0 → acc'.getD (shift w) false = acc.getD w false) →
          ∀ w, w ≠ w0 →
            (run evalStep (gs.map (rwConst b0)) acc').getD (shift w) false =
            (run evalStep gs acc).getD w false := by
        intro gs
        induction gs with
        | nil =>
          intro _ acc acc' _ _ _ hrel w hwne
          simpa [run] using hrel w hwne
        | cons g gs ih =>
          intro hgs acc acc' hlen hw0lt hw0val hrel w hwne
          have hgop : g.op = GateOp.and ∨ g.op = GateOp.or := hgs g List.mem_cons_self
          have hgsop : ∀ g' ∈ gs, g'.op = GateOp.and ∨ g'.op = GateOp.or :=
            fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')
          simp only [List.map_cons, run, List.foldl_cons]
          have hstep : evalStep acc' (rwConst b0 g) = evalStep acc g := by
            have hmap : ∀ (l : List ℕ), (∀ a ∈ l, a ≠ w0) →
                l.map (fun a => acc'.getD (shift a) false) = l.map (fun a => acc.getD a false) := by
              intro l hl
              apply List.map_congr_left
              intro a ha
              exact hrel a (hl a ha)
            rcases hgop with hop | hop <;> cases hb0 : b0
            · dsimp only [rwConst]; rw [hop]
              split_ifs with hmem
              · rw [eval_or, gate_eq g GateOp.and g.inputs hop rfl, eval_and]
                simp only [List.map_nil, List.any_nil]
                symm
                apply all_eq_false_of_mem
                rw [List.mem_map]
                exact ⟨w0, hmem, by rw [hb0] at hw0val; exact hw0val⟩
              · rw [eval_and]
                conv_rhs => rw [gate_eq g GateOp.and g.inputs hop rfl, eval_and]
                rw [List.map_map, Function.comp_def]
                congr 1
                exact hmap g.inputs (fun a ha heq => hmem (heq ▸ ha))
            · dsimp only [rwConst]; rw [hop]
              rw [eval_and]
              conv_rhs => rw [gate_eq g GateOp.and g.inputs hop rfl, eval_and]
              rw [List.map_map, Function.comp_def]
              have hm1 : (g.inputs.filter (fun w => decide (w ≠ w0))).map
                  (fun x => acc'.getD (shift x) false) =
                  (g.inputs.filter (fun w => decide (w ≠ w0))).map
                  (fun x => acc.getD x false) := by
                apply hmap
                intro a ha
                exact of_decide_eq_true (List.mem_filter.mp ha).2
              refine (congrArg (fun l => l.all id) hm1).trans ?_
              apply all_filter_eq
              intro a _ hpa
              have haeq : a = w0 := by
                by_contra hne
                exact Bool.false_ne_true (hpa.symm.trans (decide_eq_true hne))
              rw [haeq, hw0val, hb0]
            · dsimp only [rwConst]; rw [hop]
              rw [eval_or]
              conv_rhs => rw [gate_eq g GateOp.or g.inputs hop rfl, eval_or]
              rw [List.map_map, Function.comp_def]
              have hm1 : (g.inputs.filter (fun w => decide (w ≠ w0))).map
                  (fun x => acc'.getD (shift x) false) =
                  (g.inputs.filter (fun w => decide (w ≠ w0))).map
                  (fun x => acc.getD x false) := by
                apply hmap
                intro a ha
                exact of_decide_eq_true (List.mem_filter.mp ha).2
              refine (congrArg (fun l => l.any id) hm1).trans ?_
              apply any_filter_eq
              intro a _ hpa
              have haeq : a = w0 := by
                by_contra hne
                exact Bool.false_ne_true (hpa.symm.trans (decide_eq_true hne))
              rw [haeq, hw0val, hb0]
            · dsimp only [rwConst]; rw [hop]
              split_ifs with hmem
              · rw [eval_and, gate_eq g GateOp.or g.inputs hop rfl, eval_or]
                simp only [List.map_nil, List.all_nil]
                symm
                apply any_eq_true_of_mem
                rw [List.mem_map]
                exact ⟨w0, hmem, by rw [hb0] at hw0val; exact hw0val⟩
              · rw [eval_or]
                conv_rhs => rw [gate_eq g GateOp.or g.inputs hop rfl, eval_or]
                rw [List.map_map, Function.comp_def]
                congr 1
                exact hmap g.inputs (fun a ha heq => hmem (heq ▸ ha))
          change (run evalStep (gs.map (rwConst b0)) (acc' ++ [evalStep acc' (rwConst b0 g)])).getD (shift w) false =
            (run evalStep gs (acc ++ [evalStep acc g])).getD w false
          rw [hstep]
          apply ih hgsop (acc ++ [evalStep acc g]) (acc' ++ [evalStep acc g])
          · simp [List.length_append, hlen]
          · simp [List.length_append]; omega
          · rw [List.getD_append _ _ _ _ hw0lt, hw0val]
          · intro u hune
            by_cases hult : u < w0
            · have hrel_u := hrel u hune
              rw [shift_lt u hult] at hrel_u ⊢
              rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
              exact hrel_u
            · have hugt : w0 < u := by omega
              rw [shift_gt u hult]
              by_cases hu_lt : u < acc.length
              · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hu_lt]
                have hrel_u := hrel u hune
                rwa [shift_gt u hult] at hrel_u
              · by_cases hu_eq : u = acc.length
                · have h1 : (acc' ++ [evalStep acc g]).getD (u - 1) false = evalStep acc g := by
                    rw [List.getD_append_right _ _ _ _ (by omega)]
                    have hsub : u - 1 - acc'.length = 0 := by omega
                    rw [hsub]
                    rfl
                  have h2 : (acc ++ [evalStep acc g]).getD u false = evalStep acc g := by
                    rw [List.getD_append_right _ _ _ _ (by omega)]
                    have hsub : u - acc.length = 0 := by omega
                    rw [hsub]
                    rfl
                  rw [h1, h2]
                · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
          · exact hwne
      change (C'.wires x).getD (shift C.output) false = (C.wires x).getD C.output false
      rw [h_C'_wires, h_full_wires]
      exact h_tail post hpost_op accMid accPre haccMid_len hw0_lt_mid haccMid_w0 h_init_rel C.output hOutNe
    have hC'_deg : C'.lineDeg 26 (Finset.Ico 13 26) ≤ C.lineDeg 26 (Finset.Ico 13 26) := by
      let dPre := run degStep pre degInit
      have hdPre_len : dPre.length = w0 := by
        dsimp [dPre]
        rw [run_length, degInit_length, hlen_pre]
      let dMid := run degStep (pre ++ [C.gates[j]]) degInit
      have hdMid_eq : dMid = dPre ++ [degStep dPre C.gates[j]] := by
        dsimp [dMid, dPre]
        rw [run_append]
        rfl
      have hdMid_len : dMid.length = dPre.length + 1 := by
        rw [hdMid_eq, List.length_append, List.length_singleton]
      have hw0_lt_dmid : w0 < dMid.length := by omega
      have h_full_deg : C.lineDegrees 26 (Finset.Ico 13 26) = run degStep post dMid := by
        rw [lineDegrees_eq, hsplit]
        rw [show pre ++ C.gates[j] :: post = (pre ++ [C.gates[j]]) ++ post by simp [List.append_assoc]]
        rw [run_append]
      have h_C'_deg : C'.lineDegrees 26 (Finset.Ico 13 26) = run degStep (post.map (rwConst b0)) dPre := by
        rw [lineDegrees_eq]
        change run degStep (pre ++ post.map (rwConst b0)) degInit = _
        rw [run_append]
      have h_init_deg : ∀ w, w ≠ w0 → dPre.getD (shift w) 0 ≤ dMid.getD w 0 := by
        intro w hwne
        by_cases hlt : w < w0
        · rw [shift_lt w hlt, hdMid_eq, List.getD_append _ _ _ _ (by omega)]
        · have hgt : w0 < w := by omega
          rw [shift_gt w hlt, List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      have h_tail_deg : ∀ (gs : List Gate),
          (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
          ∀ (d d' : List ℕ),
          d.length = d'.length + 1 →
          w0 < d.length →
          (∀ w, w ≠ w0 → d'.getD (shift w) 0 ≤ d.getD w 0) →
          ∀ w, w ≠ w0 →
            (run degStep (gs.map (rwConst b0)) d').getD (shift w) 0 ≤
            (run degStep gs d).getD w 0 := by
        intro gs
        induction gs with
        | nil =>
          intro _ d d' _ _ hrel w hwne
          simpa [run] using hrel w hwne
        | cons g gs ih =>
          intro hgs d d' hlen hw0lt hrel w hwne
          have hgop : g.op = GateOp.and ∨ g.op = GateOp.or := hgs g List.mem_cons_self
          have hgsop : ∀ g' ∈ gs, g'.op = GateOp.and ∨ g'.op = GateOp.or :=
            fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')
          simp only [List.map_cons, run, List.foldl_cons]
          have hstep : degStep d' (rwConst b0 g) ≤ degStep d g := by
            rcases hgop with hop | hop <;> cases hb0 : b0
            · dsimp only [rwConst]; rw [hop]
              split_ifs with hmem
              · dsimp [degStep]
                rw [ld_or]
                simp
              · dsimp [degStep]
                have hg_eq : g = Gate.mk GateOp.and g.inputs := by cases g; simp at hop; subst hop; rfl
                rw [ld_and]
                conv_rhs => rw [hg_eq, ld_and]
                rw [List.map_map]
                apply sum_map_le
                intro a ha
                exact hrel a (fun heq => hmem (heq ▸ ha))
            · dsimp only [rwConst]; rw [hop]
              dsimp [degStep]
              have hg_eq : g = Gate.mk GateOp.and g.inputs := by cases g; simp at hop; subst hop; rfl
              rw [ld_and]
              conv_rhs => rw [hg_eq, ld_and]
              rw [List.map_map]
              refine le_trans (sum_map_le _ _ (fun a => d.getD a 0) ?_) (sum_filter_le _ _ _)
              intro a ha
              exact hrel a (of_decide_eq_true (List.mem_filter.mp ha).2)
            · dsimp only [rwConst]; rw [hop]
              dsimp [degStep]
              have hg_eq : g = Gate.mk GateOp.or g.inputs := by cases g; simp at hop; subst hop; rfl
              rw [ld_or]
              conv_rhs => rw [hg_eq, ld_or]
              rw [List.map_map]
              refine le_trans (max_map_le _ _ (fun a => d.getD a 0) ?_) (max_filter_le _ _ _)
              intro a ha
              exact hrel a (of_decide_eq_true (List.mem_filter.mp ha).2)
            · dsimp only [rwConst]; rw [hop]
              split_ifs with hmem
              · dsimp [degStep]
                rw [ld_and]
                simp
              · dsimp [degStep]
                have hg_eq : g = Gate.mk GateOp.or g.inputs := by cases g; simp at hop; subst hop; rfl
                rw [ld_or]
                conv_rhs => rw [hg_eq, ld_or]
                rw [List.map_map]
                apply max_map_le
                intro a ha
                exact hrel a (fun heq => hmem (heq ▸ ha))
          change (run degStep (gs.map (rwConst b0)) (d' ++ [degStep d' (rwConst b0 g)])).getD (shift w) 0 ≤
            (run degStep gs (d ++ [degStep d g])).getD w 0
          apply ih hgsop (d ++ [degStep d g]) (d' ++ [degStep d' (rwConst b0 g)])
          · simp [List.length_append, hlen]
          · simp [List.length_append]; omega
          · intro u hune
            by_cases hult : u < w0
            · have hrel_u := hrel u hune
              rw [shift_lt u hult] at hrel_u ⊢
              rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
              exact hrel_u
            · have hugt : w0 < u := by omega
              rw [shift_gt u hult]
              by_cases hu_lt : u < d.length
              · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hu_lt]
                have hrel_u := hrel u hune
                rwa [shift_gt u hult] at hrel_u
              · by_cases hu_eq : u = d.length
                · have h1 : (d' ++ [degStep d' (rwConst b0 g)]).getD (u - 1) 0 = degStep d' (rwConst b0 g) := by
                    rw [List.getD_append_right _ _ _ _ (by omega)]
                    have hsub : u - 1 - d'.length = 0 := by omega
                    rw [hsub]
                    rfl
                  have h2 : (d ++ [degStep d g]).getD u 0 = degStep d g := by
                    rw [List.getD_append_right _ _ _ _ (by omega)]
                    have hsub : u - d.length = 0 := by omega
                    rw [hsub]
                    rfl
                  rw [h1, h2]
                  exact hstep
                · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
          · exact hwne
      change (C'.lineDegrees 26 (Finset.Ico 13 26)).getD (shift C.output) 0 ≤
        (C.lineDegrees 26 (Finset.Ico 13 26)).getD C.output 0
      rw [h_C'_deg, h_full_deg]
      exact h_tail_deg post hpost_op dMid dPre hdMid_len hw0_lt_dmid h_init_deg C.output hOutNe
    exact ⟨C', hC'_size, hC'_mono, hC'_eval, hC'_deg⟩
  have delAlias : ∀ (C : Circuit), Monotone2 C → ComputesIncidence singerLines3 C →
      ∀ (j : ℕ), j < C.gates.length → ∀ (u : ℕ), u < 26 + j →
      (∀ x : List Bool, x.length = 26 → (C.wires x).getD (26 + j) false = (C.wires x).getD u false) →
      (C.lineDegrees 26 (Finset.Ico 13 26)).getD u 0 ≤ (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26 + j) 0 →
      ∃ C' : Circuit, C'.size < C.size ∧ Monotone2 C' ∧ ComputesIncidence singerLines3 C' ∧
        C'.lineDeg 26 (Finset.Ico 13 26) ≤ C.lineDeg 26 (Finset.Ico 13 26) := by
    intro C hm hc j hj u hu halias hdeg_le
    let w0 : ℕ := 26 + j
    let remap : ℕ → ℕ := fun w => if w < w0 then w else if w = w0 then u else w - 1
    have remap_lt : ∀ w, w < w0 → remap w = w := fun w hw => by dsimp only [remap]; split_ifs; rfl
    have remap_eq : remap w0 = u := by dsimp only [remap]; split_ifs <;> omega
    have remap_gt : ∀ w, w0 < w → remap w = w - 1 := fun w hw => by dsimp only [remap]; split_ifs <;> omega
    let rwAlias (g : Gate) : Gate := ⟨g.op, g.inputs.map remap⟩
    let pre := C.gates.take j
    let post := C.gates.drop (j + 1)
    let C' : Circuit := ⟨pre ++ post.map rwAlias, remap C.output⟩
    have hsplit : C.gates = pre ++ C.gates[j] :: post := list_split_at C.gates j hj
    have hlen_pre : pre.length = j := List.length_take_of_le (Nat.le_of_lt hj)
    have hpost_op : ∀ g ∈ post, g.op = GateOp.and ∨ g.op = GateOp.or := by
      intro g hg
      simpa using (hm g (List.mem_of_mem_drop hg)).1
    have hC'_size : C'.size < C.size := by
      show (pre ++ post.map rwAlias).length < C.gates.length
      rw [hsplit]
      simp [List.length_append, List.length_map]
    have hC'_mono : Monotone2 C' := by
      intro g hg
      simp only [C', List.mem_append, List.mem_map] at hg
      rcases hg with hg | ⟨g0, hg0, rfl⟩
      · exact hm g (List.mem_of_mem_take hg)
      · have hm0 := hm g0 (List.mem_of_mem_drop hg0)
        exact ⟨hm0.1, by simpa [rwAlias] using hm0.2⟩
    have hC'_eval : ComputesIncidence singerLines3 C' := by
      intro X Y
      rw [← hc X Y]
      let x := incidenceInput X Y
      have hxlen : x.length = 26 := inc_len X Y
      let accPre := run evalStep pre x
      have haccPre_len : accPre.length = w0 := by
        dsimp [accPre]
        rw [run_length, hxlen, hlen_pre]
      let accMid := run evalStep (pre ++ [C.gates[j]]) x
      have haccMid_eq : accMid = accPre ++ [evalStep accPre C.gates[j]] := by
        dsimp [accMid, accPre]
        rw [run_append]
        rfl
      have haccMid_len : accMid.length = accPre.length + 1 := by
        rw [haccMid_eq, List.length_append, List.length_singleton]
      have hw0_lt_mid : w0 < accMid.length := by omega
      have h_full_wires : C.wires x = run evalStep post accMid := by
        rw [wires_eq, hsplit]
        rw [show pre ++ C.gates[j] :: post = (pre ++ [C.gates[j]]) ++ post by simp [List.append_assoc]]
        rw [run_append]
      have h_C'_wires : C'.wires x = run evalStep (post.map rwAlias) accPre := by
        rw [wires_eq]
        change run evalStep (pre ++ post.map rwAlias) x = _
        rw [run_append]
      have h_init_rel : ∀ w, accPre.getD (remap w) false = accMid.getD w false := by
        intro w
        by_cases hlt : w < w0
        · rw [remap_lt w hlt, haccMid_eq, List.getD_append _ _ _ _ (by omega)]
        · by_cases heq : w = w0
          · subst heq
            rw [remap_eq]
            have h1 : accPre.getD u false = accMid.getD u false := by
              rw [haccMid_eq, List.getD_append _ _ _ _ (by omega)]
            have h2 : (C.wires x).getD u false = accMid.getD u false := by
              rw [h_full_wires]
              exact run_getD_lt false evalStep post accMid u (by omega)
            have h3 : (C.wires x).getD w0 false = accMid.getD w0 false := by
              rw [h_full_wires]
              exact run_getD_lt false evalStep post accMid w0 hw0_lt_mid
            rw [h1, ← h2, ← h3]
            exact (halias x hxlen).symm
          · have hgt : w0 < w := by omega
            rw [remap_gt w hgt, List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      have h_tail : ∀ (gs : List Gate) (acc acc' : List Bool),
          acc.length = acc'.length + 1 →
          w0 < acc.length →
          (∀ w, acc'.getD (remap w) false = acc.getD w false) →
          ∀ w,
            (run evalStep (gs.map rwAlias) acc').getD (remap w) false =
            (run evalStep gs acc).getD w false := by
        intro gs
        induction gs with
        | nil =>
          intro acc acc' _ _ hrel w
          simpa [run] using hrel w
        | cons g gs ih =>
          intro acc acc' hlen hw0lt hrel w
          simp only [List.map_cons, run, List.foldl_cons]
          have hstep : evalStep acc' (rwAlias g) = evalStep acc g := by
            dsimp [evalStep, rwAlias]
            rw [List.map_map]
            congr 1
            apply List.map_congr_left
            intro a _
            exact hrel a
          change (run evalStep (gs.map rwAlias) (acc' ++ [evalStep acc' (rwAlias g)])).getD (remap w) false =
            (run evalStep gs (acc ++ [evalStep acc g])).getD w false
          rw [hstep]
          apply ih (acc ++ [evalStep acc g]) (acc' ++ [evalStep acc g])
          · simp [List.length_append, hlen]
          · simp [List.length_append]; omega
          · intro z
            by_cases hzlt : z < w0
            · have hz := hrel z
              rw [remap_lt z hzlt] at hz ⊢
              rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
              exact hz
            · by_cases hzeq : z = w0
              · subst hzeq
                have hz := hrel w0
                rw [remap_eq] at hz ⊢
                rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hw0lt]
                exact hz
              · have hzgt : w0 < z := by omega
                rw [remap_gt z hzgt]
                by_cases hz_lt : z < acc.length
                · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hz_lt]
                  have hz := hrel z
                  rwa [remap_gt z hzgt] at hz
                · by_cases hz_eq : z = acc.length
                  · have h1 : (acc' ++ [evalStep acc g]).getD (z - 1) false = evalStep acc g := by
                      rw [List.getD_append_right _ _ _ _ (by omega)]
                      have hsub : z - 1 - acc'.length = 0 := by omega
                      rw [hsub]
                      rfl
                    have h2 : (acc ++ [evalStep acc g]).getD z false = evalStep acc g := by
                      rw [List.getD_append_right _ _ _ _ (by omega)]
                      have hsub : z - acc.length = 0 := by omega
                      rw [hsub]
                      rfl
                    rw [h1, h2]
                  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
      change (C'.wires x).getD (remap C.output) false = (C.wires x).getD C.output false
      rw [h_C'_wires, h_full_wires]
      exact h_tail post accMid accPre haccMid_len hw0_lt_mid h_init_rel C.output
    have hC'_deg : C'.lineDeg 26 (Finset.Ico 13 26) ≤ C.lineDeg 26 (Finset.Ico 13 26) := by
      let dPre := run degStep pre degInit
      have hdPre_len : dPre.length = w0 := by
        dsimp [dPre]
        rw [run_length, degInit_length, hlen_pre]
      let dMid := run degStep (pre ++ [C.gates[j]]) degInit
      have hdMid_eq : dMid = dPre ++ [degStep dPre C.gates[j]] := by
        dsimp [dMid, dPre]
        rw [run_append]
        rfl
      have hdMid_len : dMid.length = dPre.length + 1 := by
        rw [hdMid_eq, List.length_append, List.length_singleton]
      have hw0_lt_dmid : w0 < dMid.length := by omega
      have h_full_deg : C.lineDegrees 26 (Finset.Ico 13 26) = run degStep post dMid := by
        rw [lineDegrees_eq, hsplit]
        rw [show pre ++ C.gates[j] :: post = (pre ++ [C.gates[j]]) ++ post by simp [List.append_assoc]]
        rw [run_append]
      have h_C'_deg : C'.lineDegrees 26 (Finset.Ico 13 26) = run degStep (post.map rwAlias) dPre := by
        rw [lineDegrees_eq]
        change run degStep (pre ++ post.map rwAlias) degInit = _
        rw [run_append]
      have h_init_deg : ∀ w, dPre.getD (remap w) 0 ≤ dMid.getD w 0 := by
        intro w
        by_cases hlt : w < w0
        · rw [remap_lt w hlt, hdMid_eq, List.getD_append _ _ _ _ (by omega)]
        · by_cases heq : w = w0
          · subst heq
            rw [remap_eq]
            have h1 : dPre.getD u 0 = dMid.getD u 0 := by
              rw [hdMid_eq, List.getD_append _ _ _ _ (by omega)]
            have h2 : (C.lineDegrees 26 (Finset.Ico 13 26)).getD u 0 = dMid.getD u 0 := by
              rw [h_full_deg]
              exact run_getD_lt 0 degStep post dMid u (by omega)
            have h3 : (C.lineDegrees 26 (Finset.Ico 13 26)).getD w0 0 = dMid.getD w0 0 := by
              rw [h_full_deg]
              exact run_getD_lt 0 degStep post dMid w0 hw0_lt_dmid
            rw [h1, ← h2, ← h3]
            exact hdeg_le
          · have hgt : w0 < w := by omega
            rw [remap_gt w hgt, List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      have h_tail_deg : ∀ (gs : List Gate),
          (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
          ∀ (d d' : List ℕ),
          d.length = d'.length + 1 →
          w0 < d.length →
          (∀ w, d'.getD (remap w) 0 ≤ d.getD w 0) →
          ∀ w,
            (run degStep (gs.map rwAlias) d').getD (remap w) 0 ≤
            (run degStep gs d).getD w 0 := by
        intro gs
        induction gs with
        | nil =>
          intro _ d d' _ _ hrel w
          simpa [run] using hrel w
        | cons g gs ih =>
          intro hgs d d' hlen hw0lt hrel w
          have hgop : g.op = GateOp.and ∨ g.op = GateOp.or := hgs g List.mem_cons_self
          have hgsop : ∀ g' ∈ gs, g'.op = GateOp.and ∨ g'.op = GateOp.or :=
            fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')
          simp only [List.map_cons, run, List.foldl_cons]
          have hstep : degStep d' (rwAlias g) ≤ degStep d g := by
            rcases hgop with hop | hop
            · have hg_eq : g = Gate.mk GateOp.and g.inputs := by cases g; simp at hop; subst hop; rfl
              dsimp [degStep, rwAlias]
              rw [hop, ld_and]
              conv_rhs => rw [hg_eq, ld_and]
              rw [List.map_map]
              apply sum_map_le
              intro a _
              exact hrel a
            · have hg_eq : g = Gate.mk GateOp.or g.inputs := by cases g; simp at hop; subst hop; rfl
              dsimp [degStep, rwAlias]
              rw [hop, ld_or]
              conv_rhs => rw [hg_eq, ld_or]
              rw [List.map_map]
              apply max_map_le
              intro a _
              exact hrel a
          change (run degStep (gs.map rwAlias) (d' ++ [degStep d' (rwAlias g)])).getD (remap w) 0 ≤
            (run degStep gs (d ++ [degStep d g])).getD w 0
          apply ih hgsop (d ++ [degStep d g]) (d' ++ [degStep d' (rwAlias g)])
          · simp [List.length_append, hlen]
          · simp [List.length_append]; omega
          · intro z
            by_cases hzlt : z < w0
            · have hz := hrel z
              rw [remap_lt z hzlt] at hz ⊢
              rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
              exact hz
            · by_cases hzeq : z = w0
              · subst hzeq
                have hz := hrel w0
                rw [remap_eq] at hz ⊢
                rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hw0lt]
                exact hz
              · have hzgt : w0 < z := by omega
                rw [remap_gt z hzgt]
                by_cases hz_lt : z < d.length
                · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hz_lt]
                  have hz := hrel z
                  rwa [remap_gt z hzgt] at hz
                · by_cases hz_eq : z = d.length
                  · have h1 : (d' ++ [degStep d' (rwAlias g)]).getD (z - 1) 0 = degStep d' (rwAlias g) := by
                      rw [List.getD_append_right _ _ _ _ (by omega)]
                      have hsub : z - 1 - d'.length = 0 := by omega
                      rw [hsub]
                      rfl
                    have h2 : (d ++ [degStep d g]).getD z 0 = degStep d g := by
                      rw [List.getD_append_right _ _ _ _ (by omega)]
                      have hsub : z - d.length = 0 := by omega
                      rw [hsub]
                      rfl
                    rw [h1, h2]
                    exact hstep
                  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
      change (C'.lineDegrees 26 (Finset.Ico 13 26)).getD (remap C.output) 0 ≤
        (C.lineDegrees 26 (Finset.Ico 13 26)).getD C.output 0
      rw [h_C'_deg, h_full_deg]
      exact h_tail_deg post hpost_op dMid dPre hdMid_len hw0_lt_dmid h_init_deg C.output
    exact ⟨C', hC'_size, hC'_mono, hC'_eval, hC'_deg⟩
  have main_ind : ∀ (n : ℕ) (C : Circuit), C.size = n →
      Monotone2 C → ComputesIncidence singerLines3 C →
      HasLineDegree 26 (Finset.Ico 13 26) C 2 → 64 ≤ C.size := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have inner : ∀ (count : ℕ) (C : Circuit), C.size = n → andCount C = count →
          Monotone2 C → ComputesIncidence singerLines3 C →
          HasLineDegree 26 (Finset.Ico 13 26) C 2 → 64 ≤ C.size := by
        intro count
        induction count using Nat.strong_induction_on with
        | ind count ihAnd =>
            intro C hCsz hAndCount hm hc hd
            by_cases h1 : C.lineDeg 26 (Finset.Ico 13 26) ≤ 1
            · exact from_deg1 C hm hc h1
            · have hd2 : C.lineDeg 26 (Finset.Ico 13 26) = 2 := by
                change C.lineDeg 26 (Finset.Ico 13 26) ≤ 2 at hd
                omega
              by_cases hclean : ReadsBack 26 C ∧ (∀ g ∈ C.gates, g.inputs.length = 2) ∧
                  (∀ g ∈ C.gates, g.inputs.Nodup)
              · obtain ⟨hRB, hLen2, hNodup⟩ := hclean
                have hAO2 : IsAO2 26 C := by
                  refine ⟨?_, hRB, hLen2⟩
                  intro g hg
                  simpa using (hm g hg).1
                have hOutGe : 26 ≤ C.output := by
                  by_contra hlt
                  have hlt' : C.output < 26 := Nat.lt_of_not_ge hlt
                  have hdeg_le : C.lineDeg 26 (Finset.Ico 13 26) ≤ 1 := by
                    change (run degStep C.gates degInit).getD C.output 0 ≤ 1
                    rw [run_getD_lt 0 degStep C.gates degInit C.output (by rw [degInit_length]; exact hlt')]
                    exact degInit_getD_le C.output
                  omega
                have hOutLt : C.output < 26 + C.size := by
                  by_contra hge
                  have hge' : 26 + C.size ≤ C.output := Nat.le_of_not_lt hge
                  have hdeg0 : C.lineDeg 26 (Finset.Ico 13 26) = 0 := by
                    change (run degStep C.gates degInit).getD C.output 0 = 0
                    apply List.getD_eq_default
                    rw [run_length, degInit_length]
                    exact hge'
                  omega
                by_cases hlast : C.output + 1 = 26 + C.size
                · by_cases hasRedundant : ∃ j < C.gates.length, ∀ X Y : PlaneSet,
                      C.eval (incidenceInput X Y) = offValue C (26+j) X Y
                  · obtain ⟨j, hj, redundant⟩ := hasRedundant
                    let D := disable C j
                    have hDsize : D.gates.length = C.gates.length := by simp [D, disable]
                    have hDcompute : ComputesIncidence singerLines3 D := by
                      intro X Y
                      exact (disableEval C j X Y).trans ((redundant X Y).symm.trans (hc X Y))
                    obtain ⟨E, size, mono, computes, degree⟩ := delConst D
                      (disableMonotone2 C hm j) hDcompute j (by rwa [hDsize]) false
                      (disabledWire C 26 j hj)
                    have hEbound : HasLineDegree 26 (Finset.Ico 13 26) E 2 :=
                      degree.trans ((disableLineDeg C 26 (Finset.Ico 13 26) j).trans hd)
                    have small : E.size < C.size := by
                      change E.size < D.gates.length at size
                      rwa [hDsize] at size
                    have lower := ih E.size (by rw [← hCsz]; exact small) E rfl mono computes hEbound
                    exact lower.trans small.le
                  · let marked := Finset.Ico 13 26
                    by_cases hasAlias : ∃ j < C.gates.length, ∃ w < 26+j,
                        (C.lineDegrees 26 marked).getD w 0 ≤ (C.lineDegrees 26 marked).getD (26+j) 0 ∧
                        ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) =
                          (replaceGate C j (copyWire w)).eval (incidenceInput X Y)
                    · obtain ⟨j, hj, w, hw, order, same⟩ := hasAlias
                      let D := replaceGate C j (copyWire w)
                      have hDsize : D.gates.length = C.gates.length := by simp [D, replaceGate]
                      have hDj : j < D.gates.length := by rwa [hDsize]
                      have hDmono : Monotone2 D := replaceMonotone2 C hm j (copyWire w) (Or.inr rfl) (by simp [copyWire])
                      have hDcompute : ComputesIncidence singerLines3 D :=
                        fun X Y => (same X Y).symm.trans (hc X Y)
                      have inputOfCopy : w ∈ D.gates[j].inputs := by simp [D, replaceGate, copyWire]
                      obtain ⟨E, size, mono, computes, degree⟩ := delAlias D hDmono hDcompute j hDj w hw
                        (copiedWireValue C 26 hj hw) (degreeOfOperand D 26 marked hDj hw inputOfCopy)
                      have hEbound : HasLineDegree 26 marked E 2 :=
                        degree.trans ((copyLineDeg C 26 marked hj hw order).trans hd)
                      have small : E.size < C.size := by
                        change E.size < D.gates.length at size
                        rwa [hDsize] at size
                      have lower := ih E.size (by rw [← hCsz]; exact small) E rfl mono computes hEbound
                      exact lower.trans small.le
                    · exact exactTwoAO2 C hAO2 hNodup hc hd2 hlast
                        (fun j hj redundant => hasRedundant ⟨j, hj, redundant⟩)
                        (fun j hj w hw order equal => hasAlias ⟨j, hj, w, hw, order, equal⟩)
                        (fun D size mono computes degree => ih D.size (by omega) D rfl mono computes degree)
                        (fun D size count mono computes degree =>
                          ihAnd (andCount D) (by omega) D (size.trans hCsz) rfl mono computes degree)
                · have hk_lt : C.output - 26 + 1 < C.size := by omega
                  let k := C.output - 26 + 1
                  let D : Circuit := ⟨C.gates.take k, C.output⟩
                  have hDsz : D.size = k := by
                    change (C.gates.take k).length = k
                    exact List.length_take_of_le (Nat.le_of_lt hk_lt)
                  have hDlt : D.size < n := by rw [← hCsz, hDsz]; exact hk_lt
                  have hDmono : Monotone2 D := by
                    intro g hg
                    exact hm g (List.mem_of_mem_take hg)
                  have hsplit : C.gates = C.gates.take k ++ C.gates.drop k :=
                    (List.take_append_drop k C.gates).symm
                  have hDeval : ComputesIncidence singerLines3 D := by
                    intro X Y
                    rw [← hc X Y]
                    let x := incidenceInput X Y
                    have hxlen : x.length = 26 := inc_len X Y
                    have hlenD : (D.wires x).length = 26 + k := by
                      rw [wires_eq]
                      change (run evalStep (C.gates.take k) x).length = 26 + k
                      rw [run_length, hxlen, List.length_take_of_le (Nat.le_of_lt hk_lt)]
                    have hCeq : C.wires x = run evalStep (C.gates.drop k) (D.wires x) := by
                      rw [wires_eq, wires_eq]
                      conv_lhs => rw [hsplit]
                      rw [run_append]
                    change (D.wires x).getD C.output false = (C.wires x).getD C.output false
                    rw [hCeq]
                    exact (run_getD_lt false evalStep (C.gates.drop k) (D.wires x) C.output (by omega)).symm
                  have hDdeg : HasLineDegree 26 (Finset.Ico 13 26) D 2 := by
                    change (D.lineDegrees 26 (Finset.Ico 13 26)).getD C.output 0 ≤ 2
                    have hlenDd : (D.lineDegrees 26 (Finset.Ico 13 26)).length = 26 + k := by
                      rw [lineDegrees_eq]
                      change (run degStep (C.gates.take k) degInit).length = 26 + k
                      rw [run_length, degInit_length, List.length_take_of_le (Nat.le_of_lt hk_lt)]
                    have hCdeq : C.lineDegrees 26 (Finset.Ico 13 26) =
                        run degStep (C.gates.drop k) (D.lineDegrees 26 (Finset.Ico 13 26)) := by
                      rw [lineDegrees_eq, lineDegrees_eq]
                      conv_lhs => rw [hsplit]
                      rw [run_append]
                    have heq : (D.lineDegrees 26 (Finset.Ico 13 26)).getD C.output 0 =
                        (C.lineDegrees 26 (Finset.Ico 13 26)).getD C.output 0 := by
                      rw [hCdeq]
                      exact (run_getD_lt 0 degStep (C.gates.drop k) (D.lineDegrees 26 (Finset.Ico 13 26))
                        C.output (by omega)).symm
                    rw [heq]
                    exact hd
                  have h64 : 64 ≤ D.size := ih D.size hDlt D rfl hDmono hDeval hDdeg
                  omega
              · have hbad : ∃ j : ℕ, ∃ hj : j < C.gates.length,
                    ¬ (∀ i ∈ C.gates[j].inputs, i < 26 + j) ∨
                    C.gates[j].inputs.length ≠ 2 ∨ ¬ C.gates[j].inputs.Nodup := by
                  by_cases h1rb : ReadsBack 26 C
                  · by_cases h2len : ∀ g ∈ C.gates, g.inputs.length = 2
                    · have h3nd : ¬ ∀ g ∈ C.gates, g.inputs.Nodup := fun h => hclean ⟨h1rb, h2len, h⟩
                      push Not at h3nd
                      obtain ⟨g, hg, hnd⟩ := h3nd
                      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
                      exact ⟨j, hj, Or.inr (Or.inr hnd)⟩
                    · push Not at h2len
                      obtain ⟨g, hg, hne⟩ := h2len
                      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
                      exact ⟨j, hj, Or.inr (Or.inl hne)⟩
                  · unfold ReadsBack at h1rb
                    push Not at h1rb
                    obtain ⟨j, hj, i, hi, hij⟩ := h1rb
                    have hgate : gateAt C j = C.gates[j] := by
                      unfold gateAt
                      exact List.getD_eq_getElem _ _ hj
                    rw [hgate] at hi
                    exact ⟨j, hj, Or.inl (fun h => absurd (h i hi) (Nat.not_lt.mpr hij))⟩
                obtain ⟨j, hj, hbadj⟩ := hbad
                let g0 := C.gates[j]
                have hm0 := hm g0 (List.getElem_mem hj)
                have hop : g0.op = GateOp.and ∨ g0.op = GateOp.or := by simpa using hm0.1
                have hlen0 : g0.inputs.length ≤ 2 := hm0.2
                have hsplit : C.gates = C.gates.take j ++ g0 :: C.gates.drop (j + 1) :=
                  list_split_at C.gates j hj
                have htake_len : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
                have hwire_j : ∀ (x : List Bool), x.length = 26 →
                    let accPre := run evalStep (C.gates.take j) x
                    accPre.length = 26 + j ∧
                    (C.wires x).getD (26 + j) false = evalStep accPre g0 ∧
                    (∀ u < 26 + j, (C.wires x).getD u false = accPre.getD u false) := by
                  intro x hxlen
                  let accPre := run evalStep (C.gates.take j) x
                  have hlen_pre : accPre.length = 26 + j := by
                    dsimp [accPre]
                    rw [run_length, hxlen, htake_len]
                  let accMid := accPre ++ [evalStep accPre g0]
                  have hlen_mid : accMid.length = 26 + j + 1 := by
                    simp [accMid, hlen_pre]
                  have hfull : C.wires x = run evalStep (C.gates.drop (j + 1)) accMid := by
                    rw [wires_eq]
                    conv_lhs => rw [hsplit]
                    rw [show C.gates.take j ++ g0 :: C.gates.drop (j + 1) =
                      (C.gates.take j ++ [g0]) ++ C.gates.drop (j + 1) by simp [List.append_assoc]]
                    rw [run_append]
                    have hmid_eq : run evalStep (C.gates.take j ++ [g0]) x = accMid := by
                      rw [run_append]
                      rfl
                    rw [hmid_eq]
                  refine ⟨hlen_pre, ?_, ?_⟩
                  · rw [hfull, run_getD_lt false evalStep _ accMid (26 + j) (by omega)]
                    dsimp [accMid]
                    rw [List.getD_append_right _ _ _ _ (by omega)]
                    have hsub : 26 + j - accPre.length = 0 := by omega
                    rw [hsub]
                    rfl
                  · intro u hu
                    rw [hfull, run_getD_lt false evalStep _ accMid u (by omega)]
                    dsimp [accMid]
                    exact List.getD_append _ _ _ _ (by omega)
                have hdeg_j :
                    let dPre := run degStep (C.gates.take j) degInit
                    dPre.length = 26 + j ∧
                    (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26 + j) 0 = degStep dPre g0 ∧
                    (∀ u < 26 + j, (C.lineDegrees 26 (Finset.Ico 13 26)).getD u 0 = dPre.getD u 0) := by
                  let dPre := run degStep (C.gates.take j) degInit
                  have hlen_pre : dPre.length = 26 + j := by
                    dsimp [dPre]
                    rw [run_length, degInit_length, htake_len]
                  let dMid := dPre ++ [degStep dPre g0]
                  have hfull : C.lineDegrees 26 (Finset.Ico 13 26) =
                      run degStep (C.gates.drop (j + 1)) dMid := by
                    rw [lineDegrees_eq]
                    conv_lhs => rw [hsplit]
                    rw [show C.gates.take j ++ g0 :: C.gates.drop (j + 1) =
                      (C.gates.take j ++ [g0]) ++ C.gates.drop (j + 1) by simp [List.append_assoc]]
                    rw [run_append]
                    have hmid_eq : run degStep (C.gates.take j ++ [g0]) degInit = dMid := by
                      rw [run_append]
                      rfl
                    rw [hmid_eq]
                  refine ⟨hlen_pre, ?_, ?_⟩
                  · rw [hfull, run_getD_lt 0 degStep _ dMid (26 + j) (by simp [dMid, hlen_pre])]
                    dsimp [dMid]
                    rw [List.getD_append_right _ _ _ _ (by omega)]
                    have hsub : 26 + j - dPre.length = 0 := by omega
                    rw [hsub]
                    rfl
                  · intro u hu
                    rw [hfull, run_getD_lt 0 degStep _ dMid u (by simp [dMid, hlen_pre]; omega)]
                    dsimp [dMid]
                    exact List.getD_append _ _ _ _ (by omega)
                have finish_const : ∀ b0 : Bool,
                    (∀ x : List Bool, x.length = 26 → (C.wires x).getD (26 + j) false = b0) →
                    64 ≤ C.size := by
                  intro b0 hconst
                  obtain ⟨C', hC'sz, hC'm, hC'e, hC'd⟩ := delConst C hm hc j hj b0 hconst
                  have hC'hd : HasLineDegree 26 (Finset.Ico 13 26) C' 2 := by
                    change C'.lineDeg 26 (Finset.Ico 13 26) ≤ 2
                    omega
                  have h64 := ih C'.size (by rw [← hCsz]; exact hC'sz) C' rfl hC'm hC'e hC'hd
                  omega
                have finish_alias : ∀ u : ℕ, u < 26 + j →
                    (∀ x : List Bool, x.length = 26 → (C.wires x).getD (26 + j) false = (C.wires x).getD u false) →
                    (C.lineDegrees 26 (Finset.Ico 13 26)).getD u 0 ≤
                      (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26 + j) 0 →
                    64 ≤ C.size := by
                  intro u hu halias hdu
                  obtain ⟨C', hC'sz, hC'm, hC'e, hC'd⟩ := delAlias C hm hc j hj u hu halias hdu
                  have hC'hd : HasLineDegree 26 (Finset.Ico 13 26) C' 2 := by
                    change C'.lineDeg 26 (Finset.Ico 13 26) ≤ 2
                    omega
                  have h64 := ih C'.size (by rw [← hCsz]; exact hC'sz) C' rfl hC'm hC'e hC'hd
                  omega
                cases hin : g0.inputs with
                | nil =>
                  rcases hop with hop | hop
                  · refine finish_const true (fun x hx => ?_)
                    obtain ⟨_, hw, _⟩ := hwire_j x hx
                    rw [hw, gate_eq g0 GateOp.and [] hop hin, eval_and]
                    rfl
                  · refine finish_const false (fun x hx => ?_)
                    obtain ⟨_, hw, _⟩ := hwire_j x hx
                    rw [hw, gate_eq g0 GateOp.or [] hop hin, eval_or]
                    rfl
                | cons a rest =>
                  cases rest with
                  | nil =>
                    by_cases ha : a < 26 + j
                    · refine finish_alias a ha (fun x hx => ?_) ?_
                      · obtain ⟨_, hw, hu⟩ := hwire_j x hx
                        rw [hw, hu a ha]
                        rcases hop with hop | hop
                        · rw [gate_eq g0 GateOp.and [a] hop hin, eval_and]; simp
                        · rw [gate_eq g0 GateOp.or [a] hop hin, eval_or]; simp
                      · obtain ⟨_, hdw, hdu⟩ := hdeg_j
                        rw [hdw, hdu a ha]
                        dsimp [degStep]
                        rcases hop with hop | hop
                        · rw [gate_eq g0 GateOp.and [a] hop hin, ld_and]
                          simp
                        · rw [gate_eq g0 GateOp.or [a] hop hin, ld_or]
                          simp
                    · refine finish_const false (fun x hx => ?_)
                      obtain ⟨hlen_pre, hw, _⟩ := hwire_j x hx
                      rw [hw]
                      have hdef : (run evalStep (C.gates.take j) x).getD a false = false :=
                        List.getD_eq_default _ _ (by omega)
                      rcases hop with hop | hop
                      · rw [gate_eq g0 GateOp.and [a] hop hin, eval_and]
                        simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq]
                        rw [hdef]
                        rfl
                      · rw [gate_eq g0 GateOp.or [a] hop hin, eval_or]
                        simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq]
                        rw [hdef]
                        rfl
                  | cons b rest2 =>
                    cases rest2 with
                    | nil =>
                      by_cases ha : a < 26 + j
                      · by_cases hb : b < 26 + j
                        · have hab : a = b := by
                            rcases hbadj with hrb | hlen2 | hnd
                            · exfalso
                              apply hrb
                              intro i hi
                              rw [hin] at hi
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                              rcases hi with rfl | rfl <;> assumption
                            · exfalso
                              apply hlen2
                              rw [hin]
                              rfl
                            · rw [hin] at hnd
                              simpa using hnd
                          subst hab
                          refine finish_alias a ha (fun x hx => ?_) ?_
                          · obtain ⟨_, hw, hu⟩ := hwire_j x hx
                            rw [hw, hu a ha]
                            rcases hop with hop | hop
                            · rw [gate_eq g0 GateOp.and [a, a] hop hin, eval_and]
                              simp
                            · rw [gate_eq g0 GateOp.or [a, a] hop hin, eval_or]
                              simp
                          · obtain ⟨_, hdw, hdu⟩ := hdeg_j
                            rw [hdw, hdu a ha]
                            dsimp [degStep]
                            rcases hop with hop | hop
                            · rw [gate_eq g0 GateOp.and [a, a] hop hin, ld_and]
                              simp
                            · rw [gate_eq g0 GateOp.or [a, a] hop hin, ld_or]
                              simp
                        · rcases hop with hop | hop
                          · refine finish_const false (fun x hx => ?_)
                            obtain ⟨hlen_pre, hw, _⟩ := hwire_j x hx
                            rw [hw]
                            have hdef : (run evalStep (C.gates.take j) x).getD b false = false :=
                              List.getD_eq_default _ _ (by omega)
                            rw [gate_eq g0 GateOp.and [a, b] hop hin, eval_and]
                            simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq]
                            rw [hdef]
                            simp
                          · refine finish_alias a ha (fun x hx => ?_) ?_
                            · obtain ⟨hlen_pre, hw, hu⟩ := hwire_j x hx
                              rw [hw, hu a ha]
                              have hdef : (run evalStep (C.gates.take j) x).getD b false = false :=
                                List.getD_eq_default _ _ (by omega)
                              rw [gate_eq g0 GateOp.or [a, b] hop hin, eval_or]
                              simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq]
                              rw [hdef]
                              simp
                            · obtain ⟨_, hdw, hdu⟩ := hdeg_j
                              rw [hdw, hdu a ha]
                              dsimp [degStep]
                              rw [gate_eq g0 GateOp.or [a, b] hop hin, ld_or]
                              simp
                      · rcases hop with hop | hop
                        · refine finish_const false (fun x hx => ?_)
                          obtain ⟨hlen_pre, hw, _⟩ := hwire_j x hx
                          rw [hw]
                          have hdef : (run evalStep (C.gates.take j) x).getD a false = false :=
                            List.getD_eq_default _ _ (by omega)
                          rw [gate_eq g0 GateOp.and [a, b] hop hin, eval_and]
                          simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq]
                          rw [hdef]
                          simp
                        · by_cases hb : b < 26 + j
                          · refine finish_alias b hb (fun x hx => ?_) ?_
                            · obtain ⟨hlen_pre, hw, hu⟩ := hwire_j x hx
                              rw [hw, hu b hb]
                              have hdef : (run evalStep (C.gates.take j) x).getD a false = false :=
                                List.getD_eq_default _ _ (by omega)
                              rw [gate_eq g0 GateOp.or [a, b] hop hin, eval_or]
                              simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq]
                              rw [hdef]
                              simp
                            · obtain ⟨_, hdw, hdu⟩ := hdeg_j
                              rw [hdw, hdu b hb]
                              dsimp [degStep]
                              rw [gate_eq g0 GateOp.or [a, b] hop hin, ld_or]
                              simp
                          · refine finish_const false (fun x hx => ?_)
                            obtain ⟨hlen_pre, hw, _⟩ := hwire_j x hx
                            rw [hw]
                            have hdefa : (run evalStep (C.gates.take j) x).getD a false = false :=
                              List.getD_eq_default _ _ (by omega)
                            have hdefb : (run evalStep (C.gates.take j) x).getD b false = false :=
                              List.getD_eq_default _ _ (by omega)
                            rw [gate_eq g0 GateOp.or [a, b] hop hin, eval_or]
                            simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq]
                            rw [hdefa, hdefb]
                            rfl
                    | cons c rest3 =>
                      exfalso
                      rw [hin] at hlen0
                      simp at hlen0
      intro C hCsz hm hc hd
      exact inner (andCount C) C hCsz rfl hm hc hd
  intro x1 hm hc hd
  exact main_ind x1.size x1 rfl hm hc hd


#print axioms PG3Minimal.lowerWithoutRedundantOrAliasGates

namespace PG3EssentialPair

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_19026_clean
open PEqualNP.Outside.L_meta_19026_context (overrideWithOriginalValue)
open PG3RawLineContext PG3SilentGate PG3SilentDegree

private theorem disabledWiresBelow (gs : List Gate) (mono : binaryOps gs) (x : List Bool) (j i : ℕ) :
    (wiresFrom (gs.set j silent) x).getD i false = true → (wiresFrom gs x).getD i false = true := by
  induction gs generalizing x j with
  | nil => exact id
  | cons g gs ih =>
    have tail : binaryOps gs := fun gate mem => mono gate (List.mem_cons_of_mem g mem)
    let value := g.op.eval (g.inputs.map fun w => x.getD w false)
    cases j with
    | zero =>
      change (wiresFrom gs (x ++ [false])).getD i false = true →
        (wiresFrom gs (x ++ [value])).getD i false = true
      apply wiresFrom_mono gs (fun gate mem => (tail gate mem).1) _ _ (by simp) _ i
      intro k on
      by_cases before : k < x.length
      · simpa only [List.getD_append _ _ _ _ before] using on
      · have impossible : (x ++ [false]).getD k false = false := by
          rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_gt before)]
          cases k - x.length <;> rfl
        exact (Bool.false_ne_true (impossible.symm.trans on)).elim
    | succ j => exact ih tail (x ++ [value]) j

theorem disabledBelow (C : Circuit) (mono : Monotone2 C) (j : ℕ) (X Y : PlaneSet) :
    (disable C j).eval (incidenceInput X Y) = true → C.eval (incidenceInput X Y) = true :=
  disabledWiresBelow C.gates mono (incidenceInput X Y) j C.output

theorem equalityFromIncidentPairs (C D : Circuit) (monoD : Monotone2 D) (computes : ComputesIncidence singerLines3 C)
    (below : ∀ X Y : PlaneSet, D.eval (incidenceInput X Y) = true → C.eval (incidenceInput X Y) = true)
    (edges : ∀ p l : Fin 13, p ∈ singerLines3 l → D.eval (incidenceInput {p} {l}) = true) :
    ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) = D.eval (incidenceInput X Y) := by
  intro X Y
  have ifTrue : C.eval (incidenceInput X Y) = true → D.eval (incidenceInput X Y) = true := by
    intro accepted
    rw [computes, incidenceFun] at accepted
    obtain ⟨p, hp, l, hl, incident⟩ := of_decide_eq_true accepted
    have base := edges p l incident
    have sub : ∀ w, incidenceBits {p} {l} w = true → incidenceBits X Y w = true := by
      refine Fin.addCases ?_ ?_
      · intro q
        simp only [incidenceBits_point, decide_eq_true_eq, Finset.mem_singleton]
        rintro rfl
        exact hp
      · intro m
        simp only [incidenceBits_line, decide_eq_true_eq, Finset.mem_singleton]
        rintro rfl
        exact hl
    rw [← incidenceBits_eq] at base ⊢
    exact PEqualNP.Outside.L_meta_19006.Helpers.wires_mono D monoD _ _ sub D.output base
  by_cases accepted : C.eval (incidenceInput X Y) = true
  · exact accepted.trans (ifTrue accepted).symm
  · exact (Bool.eq_false_of_not_eq_true accepted).trans
      (Bool.eq_false_of_not_eq_true (fun h => accepted (below X Y h))).symm

theorem preservesAllIfEdges (C : Circuit) (mono : Monotone2 C) (computes : ComputesIncidence singerLines3 C)
    (j : ℕ) (edges : ∀ p l : Fin 13, p ∈ singerLines3 l → offValue C (26+j) {p} {l} = true) :
    ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) = offValue C (26+j) X Y := by
  have equals := equalityFromIncidentPairs C (disable C j) (disableMonotone2 C mono j) computes
    (disabledBelow C mono j) (fun p l inc => (disableEval C j {p} {l}).trans (edges p l inc))
  intro X Y
  exact (equals X Y).trans (disableEval C j X Y)

theorem essentialIncidentPair (C : Circuit) (mono : Monotone2 C) (computes : ComputesIncidence singerLines3 C)
    (j : ℕ) (essential : ¬ ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) = offValue C (26+j) X Y) :
    ∃ p l : Fin 13, p ∈ singerLines3 l ∧ offValue C (26+j) {p} {l} = false := by
  by_contra! none
  exact essential (preservesAllIfEdges C mono computes j
    (fun p l incident => Bool.eq_true_of_not_eq_false (none p l incident)))

theorem essentialSignalTrue (C : Circuit) (computes : ComputesIncidence singerLines3 C)
    (j : ℕ) (p l : Fin 13) (incident : p ∈ singerLines3 l) (off : offValue C (26+j) {p} {l} = false) :
    wireValue C (26+j) {p} {l} = true := by
  by_contra! notOn
  have zero := Bool.eq_false_of_not_eq_true notOn
  have same := overrideWithOriginalValue C (incidenceInput {p} {l}) (26+j)
  change PEqualNP.Outside.L_meta_19026_context.overrideWires (26+j) (wireValue C (26+j) {p} {l})
    (incidenceInput {p} {l}) C.gates = C.wires (incidenceInput {p} {l}) at same
  rw [zero] at same
  have output : offValue C (26+j) {p} {l} = C.eval (incidenceInput {p} {l}) :=
    congrArg (fun wires : List Bool => wires.getD C.output false) same
  rw [off, computes] at output
  simp [incidenceFun, incident] at output

#print axioms preservesAllIfEdges
#print axioms essentialIncidentPair

end PG3EssentialPair

namespace PG3CopyLine

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_19026_clean PEqualNP.Outside.L_meta_19026_context
open PEqualNP.Outside.L_meta_5869 (val val_ofFn)
open PG3RawLineContext PG3SilentGate PG3SilentDegree PG3EssentialPair

def copyLine (l : Fin 13) : Gate := ⟨GateOp.or, [(Fin.natAdd 13 l).val]⟩

private theorem copySignal (C : Circuit) (l : Fin 13) (X Y : PlaneSet) :
    (copyLine l).op.eval ((copyLine l).inputs.map fun w => wireValue C w X Y) = decide (l ∈ Y) := by
  simp only [copyLine, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
  change val C (incidenceInput X Y) (Fin.natAdd 13 l).val = decide (l ∈ Y)
  rw [← incidenceBits_eq, val_ofFn, incidenceBits_line]

private theorem originalOutput (C : Circuit) (j : ℕ) (context : PlaneSet → Bool)
    (override : ∀ X Y : PlaneSet, ∀ z : Bool,
      (overrideWires (26+j) z (incidenceInput X Y) C.gates).getD C.output false =
        (offValue C (26+j) X Y || (z && context X))) (X Y : PlaneSet) :
    C.eval (incidenceInput X Y) = (offValue C (26+j) X Y || (wireValue C (26+j) X Y && context X)) := by
  have h := override X Y (wireValue C (26+j) X Y)
  unfold PG3RawLineContext.wireValue at h
  rwa [overrideWithOriginalValue] at h

theorem commonLineCopyPreserves (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    {j : ℕ} (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    (l : Fin 13) (common : ∀ b : Fin 2, l ∈ rawLineSupport C (opnd C j b))
    (context : PlaneSet → Bool)
    (override : ∀ X Y : PlaneSet, ∀ z : Bool,
      (overrideWires (26+j) z (incidenceInput X Y) C.gates).getD C.output false =
        (offValue C (26+j) X Y || (z && context X)))
    (required : ∀ p m : Fin 13, p ∈ singerLines3 m → offValue C (26+j) {p} {m} = false → m = l) :
    ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) = (replaceGate C j (copyLine l)).eval (incidenceInput X Y) := by
  have original := originalOutput C j context override
  let D := replaceGate C j (copyLine l)
  have earlier : ∀ w ∈ (copyLine l).inputs, w < 26+j := by
    intro w h
    simp only [copyLine, List.mem_singleton] at h
    rw [h]
    have bound := (Fin.natAdd 13 l).isLt
    omega
  have new (X Y : PlaneSet) : D.eval (incidenceInput X Y) =
      (offValue C (26+j) X Y || (decide (l ∈ Y) && context X)) := by
    change (replaceGate C j (copyLine l)).eval (incidenceInput X Y) = _
    rw [replaceGateEval C j (copyLine l) valid earlier, copySignal, override]
  refine equalityFromIncidentPairs C D (replaceMonotone2 C (fun g hg => ⟨ao.1 g hg, (ao.2.2 g hg).le⟩)
    j (copyLine l) (Or.inr rfl) (by simp [copyLine])) computes ?_ ?_
  · intro X Y accepted
    rw [new, Bool.or_eq_true_iff, Bool.and_eq_true_iff] at accepted
    rw [original, Bool.or_eq_true_iff, Bool.and_eq_true_iff]
    rcases accepted with rest | ⟨line, active⟩
    · exact Or.inl rest
    · have signal := (signalOperands C ao valid andOp X Y).mpr
        (fun b => rawLineActive C (common b) (of_decide_eq_true line))
      exact Or.inr ⟨signal, active⟩
  · intro p m incident
    have accepted : C.eval (incidenceInput {p} {m}) = true := by
      rw [computes]
      simp [incidenceFun, incident]
    rw [original, Bool.or_eq_true_iff, Bool.and_eq_true_iff] at accepted
    rw [new, Bool.or_eq_true_iff, Bool.and_eq_true_iff]
    by_cases rest : offValue C (26+j) {p} {m} = true
    · exact Or.inl rest
    · have eq := required p m incident (Bool.eq_false_of_not_eq_true rest)
      exact Or.inr ⟨by simp [eq], (accepted.resolve_left rest).2⟩

theorem copyLineWhenRawSupportIsSufficient (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    {j : ℕ} (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    (degree : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2)
    (essential : ∃ p l : Fin 13, p ∈ singerLines3 l ∧ offValue C (26+j) {p} {l} = false)
    (rawSufficient : ∀ b p l, p ∈ singerLines3 l → offValue C (26+j) {p} {l} = false →
      val C (incidenceInput {p} {l}) (opnd C j b) = true →
      l ∈ rawLineSupport C (opnd C j b))
    (few : (rawLineSupport C (opnd C j 0) ∩ rawLineSupport C (opnd C j 1)).card ≤ 1) :
    ∃ l : Fin 13, ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) =
      (replaceGate C j (copyLine l)).eval (incidenceInput X Y) := by
  obtain ⟨context, override⟩ := pointOverrideDecomposition C ao degree bound
  have original := originalOutput C j context override
  have requiredBoth (p l : Fin 13) (incident : p ∈ singerLines3 l)
      (noOther : offValue C (26+j) {p} {l} = false) (b : Fin 2) : l ∈ rawLineSupport C (opnd C j b) := by
    have accepted : C.eval (incidenceInput {p} {l}) = true := by
      rw [computes]
      simp [incidenceFun, incident]
    rw [original, noOther, Bool.false_or, Bool.and_eq_true_iff] at accepted
    exact rawSufficient b p l incident noOther ((signalOperands C ao valid andOp {p} {l}).mp accepted.1 b)
  obtain ⟨p, l, incident, noOther⟩ := essential
  have common := requiredBoth p l incident noOther
  refine ⟨l, commonLineCopyPreserves C ao computes valid andOp l common context override ?_⟩
  intro q m inc neq
  have both := requiredBoth q m inc neq
  exact Finset.card_le_one.mp few m (Finset.mem_inter.mpr ⟨both 0, both 1⟩)
    l (Finset.mem_inter.mpr ⟨common 0, common 1⟩)

#print axioms commonLineCopyPreserves
#print axioms copyLineWhenRawSupportIsSufficient

end PG3CopyLine

namespace PG3EssentialOr

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_19026_context
open PEqualNP.Outside.L_meta_5869 (val val_or)
open PG3RawLineContext PG3SilentGate PG3SilentDegree PG3EssentialPair

def gateSignal (C : Circuit) (gate : Gate) (X Y : PlaneSet) : Bool :=
  gate.op.eval (gate.inputs.map fun w => wireValue C w X Y)

theorem replacePreservesIfDominated (C : Circuit) (mono : Monotone2 C) (computes : ComputesIncidence singerLines3 C)
    {j : ℕ} (valid : j < C.gates.length) (gate : Gate)
    (earlier : ∀ w ∈ gate.inputs, w < 26+j)
    (operation : gate.op = GateOp.and ∨ gate.op = GateOp.or) (binary : gate.inputs.length ≤ 2)
    (origSignal : ∀ X Y : PlaneSet, gateSignal C gate X Y = true → wireValue C (26+j) X Y = true)
    (required : ∀ p l : Fin 13, p ∈ singerLines3 l → offValue C (26+j) {p} {l} = false →
      gateSignal C gate {p} {l} = true) :
    ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) = (replaceGate C j gate).eval (incidenceInput X Y) := by
  let D := replaceGate C j gate
  have new (X Y : PlaneSet) : D.eval (incidenceInput X Y) =
      (overrideWires (26+j) (gateSignal C gate X Y) (incidenceInput X Y) C.gates).getD C.output false :=
    replaceGateEval C j gate valid earlier X Y
  have orig (X Y : PlaneSet) :
      (overrideWires (26+j) (wireValue C (26+j) X Y) (incidenceInput X Y) C.gates).getD C.output false =
        C.eval (incidenceInput X Y) := by
    unfold PG3RawLineContext.wireValue
    rw [overrideWithOriginalValue]
    rfl
  refine equalityFromIncidentPairs C D (replaceMonotone2 C mono j gate operation binary) computes ?_ ?_
  · intro X Y accepted
    rw [new] at accepted
    rw [← orig]
    exact overrideMonotoneSignal C.gates (fun g hg => (mono g hg).1) _ _ _ (origSignal X Y) accepted
  · intro p l incident
    rw [new]
    by_cases on : gateSignal C gate {p} {l} = true
    · rw [on.trans (origSignal {p} {l} on).symm, orig, computes]
      simp [incidenceFun, incident]
    · have also := Bool.eq_false_of_not_eq_true on
      rw [also]
      change offValue C (26+j) {p} {l} = true
      exact Bool.eq_true_of_not_eq_false (fun off => on (required p l incident off))

theorem copyPreservesIfDominated (C : Circuit) (mono : Monotone2 C) (computes : ComputesIncidence singerLines3 C)
    {j w : ℕ} (valid : j < C.gates.length) (earlier : w < 26+j)
    (origSignal : ∀ X Y : PlaneSet, wireValue C w X Y = true → wireValue C (26+j) X Y = true)
    (required : ∀ p l : Fin 13, p ∈ singerLines3 l → offValue C (26+j) {p} {l} = false →
      wireValue C w {p} {l} = true) :
    ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) = (replaceGate C j (copyWire w)).eval (incidenceInput X Y) := by
  apply replacePreservesIfDominated C mono computes valid (copyWire w) (by simpa [copyWire]) (Or.inr rfl) (by simp [copyWire])
  · simpa [gateSignal, copyWire, GateOp.eval] using origSignal
  · simpa [gateSignal, copyWire, GateOp.eval] using required

theorem orCopyPreserves (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    {j w : ℕ} (valid : j < C.gates.length) (orOp : (gateAt C j).op = GateOp.or)
    (member : w ∈ (gateAt C j).inputs) (earlier : w < 26+j)
    (required : ∀ p l : Fin 13, p ∈ singerLines3 l → offValue C (26+j) {p} {l} = false →
      wireValue C w {p} {l} = true) :
    ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) = (replaceGate C j (copyWire w)).eval (incidenceInput X Y) := by
  have mono : Monotone2 C := fun g hg => ⟨ao.1 g hg, (ao.2.2 g hg).le⟩
  refine copyPreservesIfDominated C mono computes valid earlier ?_ required
  intro X Y on
  change val C (incidenceInput X Y) (26+j) = true
  exact (val_or (by simp [incidenceInput]) valid orOp).mpr ⟨w, member, earlier, on⟩

theorem essentialOrOperand (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    {j w : ℕ} (valid : j < C.gates.length) (orOp : (gateAt C j).op = GateOp.or)
    (member : w ∈ (gateAt C j).inputs) (earlier : w < 26+j)
    (noCopy : ¬ ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) =
      (replaceGate C j (copyWire w)).eval (incidenceInput X Y)) :
    ∃ p l : Fin 13, p ∈ singerLines3 l ∧ offValue C (26+j) {p} {l} = false ∧ wireValue C w {p} {l} = false := by
  by_contra! absent
  exact noCopy (orCopyPreserves C ao computes valid orOp member earlier
    (fun p l incident off => Bool.eq_true_of_not_eq_false (absent p l incident off)))

#print axioms essentialOrOperand
#print axioms copyPreservesIfDominated

end PG3EssentialOr

namespace PG3ReducedDirty

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PG3RawLineContext PG3NormalizedLeaf PG3PointOnlyGate PG3EssentialPair

theorem lowerFromEssentialDirty
    (exception : ∀ C : Circuit, IsAO2 26 C → (∀ g ∈ C.gates, g.inputs.Nodup) →
      ComputesIncidence singerLines3 C → C.lineDeg 26 (Finset.Ico 13 26) = 2 →
      C.output + 1 = 26 + C.size → C.size ≤ 63 → leafDirty C →
      (∀ j < C.gates.length, ∃ p l : Fin 13,
        p ∈ singerLines3 l ∧ offValue C (26+j) {p} {l} = false) →
      (∀ j < C.gates.length,
        (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2 →
        wireValue C (26+j) Finset.univ ∅ = false) →
      False) :
    ∀ C : Circuit, Monotone2 C → ComputesIncidence singerLines3 C →
      HasLineDegree 26 (Finset.Ico 13 26) C 2 → 64 ≤ C.size := by
  apply PG3Minimal.lowerWithoutRedundantOrAliasGates PEqualNP.Outside.L_meta_17597
  intro C ao distinct computes degree rooted essential _ _ _
  by_cases dirty : leafDirty C
  · by_contra! small
    have mono : Monotone2 C := fun g hg => ⟨ao.1 g hg, (ao.2.2 g hg).le⟩
    apply exception C ao distinct computes degree rooted (by omega) dirty
      (fun j valid => essentialIncidentPair C mono computes j (essential j valid))
    intro j valid gateDegree
    by_contra! allPoints
    have bound : HasLineDegree 26 (Finset.Ico 13 26) C 2 := by
      exact degree.le
    have silent := degreeTwoPointOnlySilent C ao.1 computes gateDegree bound (Bool.eq_true_of_not_eq_false allPoints)
    exact essential j valid silent
  · exact normalizedCleanLower C ao computes dirty

#print axioms lowerFromEssentialDirty

end PG3ReducedDirty

namespace PG3LiveDegree

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_5869 (gateAt_eq)
open PEqualNP.Outside.L_meta_19026_clean
open PG3RawLineContext PG3SilentGate PG3SilentDegree

theorem lowDegreeWireUnchanged (C : Circuit) (ao : IsAO2 26 C) (j limit : ℕ) (replacement : Gate)
    (high : limit < (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0) (X Y : PlaneSet) :
    ∀ w < 26 + C.gates.length, (C.lineDegrees 26 (Finset.Ico 13 26)).getD w 0 ≤ limit →
      ((replaceGate C j replacement).wires (incidenceInput X Y)).getD w false =
        (C.wires (incidenceInput X Y)).getD w false := by
  let inputs := incidenceInput X Y
  let gs := C.gates.set j replacement
  have length : inputs.length = 26 := by simp [inputs, incidenceInput]
  have modLength : gs.length = C.gates.length := by simp [gs]
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro available low
    change (wiresFrom gs inputs).getD w false = (wiresFrom C.gates inputs).getD w false
    by_cases base : w < 26
    · rw [getD_wiresFrom_lt _ _ _ (by omega), getD_wiresFrom_lt _ _ _ (by omega)]
    · let k := w - 26
      have index : w = 26+k := by omega
      have valid : k < C.gates.length := by omega
      have validMod : k < gs.length := by omega
      have different : k ≠ j := by
        intro equal
        rw [index, equal] at low
        omega
      have same : gs[k] = C.gates[k] := List.getElem_set_of_ne (Ne.symm different) replacement validMod
      rw [index, ← length, getD_wiresFrom_gate _ _ _ validMod, getD_wiresFrom_gate _ _ _ valid, same, length]
      congr 1
      apply List.map_congr_left
      intro u member
      have earlier : u < 26+k := ao.2.1 k valid u (by simpa only [gateAt_eq valid] using member)
      simp only [ite_eq_left earlier]
      apply ih u (by omega) (by omega)
      exact (degreeOfOperand C 26 (Finset.Ico 13 26) valid earlier member).trans (index ▸ low)

theorem essentialGateDegree (C : Circuit) (ao : IsAO2 26 C) (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2)
    (out : C.output < 26+C.gates.length) (j : ℕ)
    (essential : ∃ p l : Fin 13, p ∈ singerLines3 l ∧ offValue C (26+j) {p} {l} = false)
    (computes : ComputesIncidence singerLines3 C) : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 ≤ 2 := by
  by_contra! high
  obtain ⟨p, l, incident, off⟩ := essential
  have eq := lowDegreeWireUnchanged C ao j 2 silent high {p} {l} C.output out bound
  change (disable C j).eval (incidenceInput {p} {l}) = C.eval (incidenceInput {p} {l}) at eq
  rw [disableEval, off, computes] at eq
  simp [incidenceFun, incident] at eq

#print axioms essentialGateDegree

end PG3LiveDegree

namespace PG3ZeroDegree

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_5869 (gateAt_eq val val_ofFn)
open PEqualNP.Outside.L_meta_19026_clean
open PG3RawLineContext PG3SilentDegree

theorem zeroDegreeIgnoresLines (C : Circuit) (ao : IsAO2 26 C) (X Y Z : PlaneSet) :
    ∀ w < 26+C.gates.length, (C.lineDegrees 26 (Finset.Ico 13 26)).getD w 0 = 0 →
      wireValue C w X Y = wireValue C w X Z := by
  let xy := incidenceInput X Y
  let xz := incidenceInput X Z
  have lenXY : xy.length = 26 := by simp [xy, incidenceInput]
  have lenXZ : xz.length = 26 := by simp [xz, incidenceInput]
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro available zero
    by_cases raw : w < 26
    · have point : w < 13 := by
        by_contra! line
        rw [degreeOfRawInput C 26 (Finset.Ico 13 26) raw, ite_eq_left (Finset.mem_Ico.mpr ⟨line, raw⟩)] at zero
        omega
      let p : Fin 13 := ⟨w, point⟩
      change val C (incidenceInput X Y) (Fin.castAdd 13 p).val = val C (incidenceInput X Z) (Fin.castAdd 13 p).val
      rw [← incidenceBits_eq X Y, ← incidenceBits_eq X Z, val_ofFn, val_ofFn, incidenceBits_point, incidenceBits_point]
    · let j := w-26
      have index : w = 26+j := by omega
      have valid : j < C.gates.length := by omega
      change (wiresFrom C.gates xy).getD w false = (wiresFrom C.gates xz).getD w false
      have left := getD_wiresFrom_gate C.gates xy j valid
      have right := getD_wiresFrom_gate C.gates xz j valid
      rw [lenXY] at left
      rw [lenXZ] at right
      rw [index, left, right]
      congr 1
      apply List.map_congr_left
      intro u member
      have earlier : u < 26+j := ao.2.1 j valid u (by simpa only [gateAt_eq valid] using member)
      simp only [ite_eq_left earlier]
      apply ih u (by omega) (by omega)
      have d := degreeOfOperand C 26 (Finset.Ico 13 26) valid earlier member
      rw [← index, zero] at d
      omega

#print axioms zeroDegreeIgnoresLines

end PG3ZeroDegree

namespace PG3TwoPointDisjunction

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity PEqualNP.TopForm
open PEqualNP.Outside.L_meta_5869 (val val_ofFn)
open PG3RawLineContext PG3ZeroDegree PG3SilentGate PG3SilentDegree PG3EssentialOr PG3EssentialPair

theorem pointInputValue (C : Circuit) (p : Fin 13) (X Y : PlaneSet) :
    wireValue C p.val X Y = decide (p ∈ X) := by
  change val C (incidenceInput X Y) (Fin.castAdd 13 p).val = _
  rw [← incidenceBits_eq, val_ofFn, incidenceBits_point]

private theorem pointDisjunctionOn (C : Circuit) (p q : Fin 13) (X Y : PlaneSet) :
    gateSignal C (pointDisjunction p q) X Y = true ↔ p ∈ X ∨ q ∈ X := by
  simp [gateSignal, pointDisjunction, GateOp.eval, pointInputValue]

theorem replaceDegreeZeroWireByTwoPoints (C : Circuit) (ao : IsAO2 26 C)
    (computes : ComputesIncidence singerLines3 C) {j : ℕ} (valid : j < C.gates.length)
    (p q : Fin 13)
    (onP : wireValue C (26+j) {p} ∅ = true) (onQ : wireValue C (26+j) {q} ∅ = true)
    (covers : ∀ r l : Fin 13, r ∈ singerLines3 l → offValue C (26+j) {r} {l} = false → r = p ∨ r = q) :
    (∀ X Y : PlaneSet, C.eval (incidenceInput X Y) =
      (replaceGate C j (pointDisjunction p q)).eval (incidenceInput X Y)) ∧
    (replaceGate C j (pointDisjunction p q)).lineDeg 26 (Finset.Ico 13 26) ≤
      C.lineDeg 26 (Finset.Ico 13 26) := by
  have mono : Monotone2 C := fun g hg => ⟨ao.1 g hg, (ao.2.2 g hg).le⟩
  have earlier : ∀ w ∈ (pointDisjunction p q).inputs, w < 26+j := by
    intro w h
    simp only [pointDisjunction, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · have := p.isLt; omega
    · have := q.isLt; omega
  refine ⟨replacePreservesIfDominated C mono computes valid (pointDisjunction p q) earlier (Or.inr rfl)
    (by simp [pointDisjunction]) ?_ ?_, replaceWithPointDisjunctionDegree C valid p q⟩
  · intro X Y on
    have whenPoint (r : Fin 13) (mem : r ∈ X) (active : wireValue C (26+j) {r} ∅ = true) :
        wireValue C (26+j) X Y = true :=
      wireMonotone C ao (Finset.singleton_subset_iff.mpr mem) (Finset.empty_subset Y) _ active
    rcases (pointDisjunctionOn C p q X Y).mp on with hp | hq
    · exact whenPoint p hp onP
    · exact whenPoint q hq onQ
  · intro r l incident off
    have oneOf := covers r l incident off
    apply (pointDisjunctionOn C p q {r} {l}).mpr
    rcases oneOf with rfl | rfl
    · exact Or.inl (Finset.mem_singleton_self _)
    · exact Or.inr (Finset.mem_singleton_self _)

noncomputable def essentialPoints (C : Circuit) (j : ℕ) : PlaneSet := by
  classical
  exact Finset.univ.filter fun p : Fin 13 =>
    ∃ l : Fin 13, p ∈ singerLines3 l ∧ offValue C (26+j) {p} {l} = false

theorem memEssentialPoints (C : Circuit) (j : ℕ) (p : Fin 13) :
    p ∈ essentialPoints C j ↔ ∃ l : Fin 13, p ∈ singerLines3 l ∧ offValue C (26+j) {p} {l} = false := by
  classical
  simp [essentialPoints]

theorem replaceAndWithAtMostTwoEssentialPoints (C : Circuit) (ao : IsAO2 26 C)
    (computes : ComputesIncidence singerLines3 C) {j : ℕ} (valid : j < C.gates.length)
    (zero : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 0)
    (needed : ∃ p l : Fin 13, p ∈ singerLines3 l ∧ offValue C (26+j) {p} {l} = false)
    (few : (essentialPoints C j).card ≤ 2) :
    ∃ p q : Fin 13, (∀ X Y : PlaneSet, C.eval (incidenceInput X Y) =
      (replaceGate C j (pointDisjunction p q)).eval (incidenceInput X Y)) ∧
      (replaceGate C j (pointDisjunction p q)).lineDeg 26 (Finset.Ico 13 26) ≤ C.lineDeg 26 (Finset.Ico 13 26) := by
  let S := essentialPoints C j
  obtain ⟨p, l, inc, off⟩ := needed
  have pMem : p ∈ S := (memEssentialPoints C j p).mpr ⟨l, inc, off⟩
  have shape : ∃ a b : Fin 13, S = {a,b} := by
    by_cases two : 1 < S.card
    · obtain ⟨a, ha, b, hb, diff⟩ := Finset.one_lt_card.mp two
      have included : ({a,b} : PlaneSet) ⊆ S := by
        intro q h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl <;> assumption
      refine ⟨a, b, (Finset.eq_of_subset_of_card_le included ?_).symm⟩
      simpa [diff] using few
    · refine ⟨p, p, ?_⟩
      ext q
      simp only [Finset.mem_insert, Finset.mem_singleton, or_self]
      constructor
      · intro mem
        exact Finset.card_le_one.mp (Nat.le_of_not_gt two) q mem p pMem
      · rintro rfl
        exact pMem
  obtain ⟨a, b, eq⟩ := shape
  have singleton (r : Fin 13) (mem : r ∈ S) : wireValue C (26+j) {r} ∅ = true := by
    obtain ⟨m, incident, offValueFalse⟩ := (memEssentialPoints C j r).mp mem
    have on := essentialSignalTrue C computes j r m incident offValueFalse
    exact (zeroDegreeIgnoresLines C ao {r} {m} ∅ (26+j) (by omega) zero).symm.trans on
  refine ⟨a, b, replaceDegreeZeroWireByTwoPoints C ao computes valid a b
    (singleton a (by rw [eq]; simp)) (singleton b (by rw [eq]; simp)) ?_⟩
  intro r m incident offValueFalse
  have mem : r ∈ S := (memEssentialPoints C j r).mpr ⟨m, incident, offValueFalse⟩
  rw [eq] at mem
  simpa using mem

#print axioms replaceDegreeZeroWireByTwoPoints
#print axioms replaceAndWithAtMostTwoEssentialPoints

end PG3TwoPointDisjunction

namespace PG3SmallLineWitness

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_5869 (val val_ofFn val_or val_and binaryInputs gateAt_eq gateAt_mem)
open PG3RawLineContext PG3SilentDegree

theorem acceptedOnFewLines (C : Circuit) (ao : IsAO2 26 C) (X : PlaneSet) :
    ∀ w < 26+C.gates.length, ∀ Y : PlaneSet, val C (incidenceInput X Y) w = true →
      ∃ Z ⊆ Y, Z.card ≤ (C.lineDegrees 26 (Finset.Ico 13 26)).getD w 0 ∧
        val C (incidenceInput X Z) w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro available Y on
    by_cases input : w < 26
    · by_cases point : w < 13
      · let p : Fin 13 := ⟨w, point⟩
        have read (L : PlaneSet) : val C (incidenceInput X L) w = decide (p ∈ X) := by
          change val C (incidenceInput X L) (Fin.castAdd 13 p).val = _
          rw [← incidenceBits_eq, val_ofFn, incidenceBits_point]
        refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
        rw [read] at on ⊢
        exact on
      · let l : Fin 13 := ⟨w-13, by omega⟩
        have idx : (Fin.natAdd 13 l).val = w := by simp [l]; omega
        have read (L : PlaneSet) : val C (incidenceInput X L) w = decide (l ∈ L) := by
          rw [← idx, ← incidenceBits_eq, val_ofFn, incidenceBits_line]
        rw [read] at on
        refine ⟨{l}, Finset.singleton_subset_iff.mpr (of_decide_eq_true on), ?_, ?_⟩
        · rw [degreeOfRawInput C 26 (Finset.Ico 13 26) input,
            ite_eq_left (Finset.mem_Ico.mpr ⟨by omega, input⟩)]
          simp
        · simp [read]
    · obtain ⟨j, rfl⟩ : ∃ j, w = 26+j := ⟨w-26, by omega⟩
      have valid : j < C.gates.length := by omega
      have earlier (u : ℕ) (member : u ∈ (gateAt C j).inputs) : u < 26+j := ao.2.1 j valid u member
      have len (L : PlaneSet) : (incidenceInput X L).length = 26 := by simp [incidenceInput]
      rcases ao.1 _ (gateAt_mem valid) with andOp | orOp
      · obtain ⟨a, b, pair⟩ := binaryInputs ao valid
        have h := (val_and (len Y) valid andOp).mp on
        have memA : a ∈ (gateAt C j).inputs := by simp [pair]
        have memB : b ∈ (gateAt C j).inputs := by simp [pair]
        obtain ⟨A, subA, countA, onA⟩ := ih a (earlier a memA) (by have := earlier a memA; omega) Y (h a memA).2
        obtain ⟨B, subB, countB, onB⟩ := ih b (earlier b memB) (by have := earlier b memB; omega) Y (h b memB).2
        refine ⟨A ∪ B, Finset.union_subset subA subB, ?_, ?_⟩
        · have degree := degreeWithEarlierOperands C 26 (Finset.Ico 13 26) valid (fun i hi =>
              earlier i (by simpa only [gateAt_eq valid] using hi))
          rw [← gateAt_eq valid] at degree
          have unionCount := Finset.card_union_le A B
          simp only [Gate.lineDegree, andOp, ite_true, pair, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, Nat.add_zero] at degree
          omega
        · apply (val_and (len (A ∪ B)) valid andOp).mpr
          intro u member
          refine ⟨earlier u member, ?_⟩
          rw [pair] at member
          rcases List.mem_cons.mp member with rfl | tail
          · exact lineMonotone C ao X Finset.subset_union_left _ onA
          · obtain rfl := List.mem_singleton.mp tail
            exact lineMonotone C ao X Finset.subset_union_right _ onB
      · obtain ⟨u, member, before, active⟩ := (val_or (len Y) valid orOp).mp on
        obtain ⟨Z, zs, count, onZ⟩ := ih u before (by omega) Y active
        have degree := degreeOfOperand C 26 (Finset.Ico 13 26) valid before
          (by simpa only [gateAt_eq valid] using member)
        exact ⟨Z, zs, count.trans degree, (val_or (len Z) valid orOp).mpr ⟨u, member, before, onZ⟩⟩

#print axioms acceptedOnFewLines

end PG3SmallLineWitness

namespace PG3RootAnd

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_5869 (gateAt_eq opndBound opndMem val)
open PEqualNP.Outside.L_meta_19026_clean
open PG3RawLineContext PG3SilentDegree PG3SmallLineWitness PG3ZeroDegree

private theorem missesTwoLines : ∀ l m : Fin 13, ∃ p : Fin 13,
    p ∉ singerLines3 l ∧ p ∉ singerLines3 m := by decide +kernel

private theorem missesSmallSet (Y : PlaneSet) (few : Y.card ≤ 2) : ∃ p : Fin 13, ∀ l ∈ Y, p ∉ singerLines3 l := by
  by_cases atLeastTwo : 1 < Y.card
  · obtain ⟨l, hl, m, hm, different⟩ := Finset.one_lt_card.mp atLeastTwo
    obtain ⟨p, missL, missM⟩ := missesTwoLines l m
    have contains : ({l, m} : PlaneSet) ⊆ Y := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have size : Y.card ≤ ({l, m} : PlaneSet).card := by simpa [different] using few
    have shape := Finset.eq_of_subset_of_card_le contains size
    exact ⟨p, by rw [← shape]; simpa using And.intro missL missM⟩
  · by_cases nonempty : Y.Nonempty
    · obtain ⟨l, mem⟩ := nonempty
      obtain ⟨p, miss, _⟩ := missesTwoLines l l
      refine ⟨p, ?_⟩
      intro m hm
      have eq := Finset.card_le_one.mp (Nat.le_of_not_gt atLeastTwo) m hm l mem
      simpa [eq] using miss
    · exact ⟨0, fun l hl => (nonempty ⟨l, hl⟩).elim⟩

private theorem pointMonotone (C : Circuit) (mono : Monotone2 C) {X X' : PlaneSet}
    (sub : X ⊆ X') (Y : PlaneSet) (w : ℕ)
    (on : val C (incidenceInput X Y) w = true) : val C (incidenceInput X' Y) w = true := by
  have inputs : ∀ u, incidenceBits X Y u = true → incidenceBits X' Y u = true := by
    intro u
    refine Fin.addCases (m := 13) (n := 13) ?_ ?_ u
    · intro p
      simpa only [incidenceBits_point, decide_eq_true_eq] using (fun h : p ∈ X => sub h)
    · intro l
      simp only [incidenceBits_line, imp_self]
  rw [← incidenceBits_eq X Y] at on
  rw [← incidenceBits_eq X' Y]
  exact PEqualNP.Outside.L_meta_19006.Helpers.wires_mono C mono _ _ inputs w on

private theorem diagonal : ∀ p : Fin 13, p ∈ singerLines3 p := by decide +kernel

theorem rootAndOneOperandWithoutRawLines (C : Circuit) (ao : IsAO2 26 C)
    (computes : ComputesIncidence singerLines3 C) {j : ℕ} (valid : j < C.gates.length)
    (output : C.output = 26+j) (andOp : (gateAt C j).op = GateOp.and) :
    rawLineSupport C (opnd C j 0) = ∅ ∨ rawLineSupport C (opnd C j 1) = ∅ := by
  by_contra! both
  obtain ⟨l, left⟩ := both.1
  obtain ⟨m, right⟩ := both.2
  obtain ⟨p, missL, missM⟩ := missesTwoLines l m
  let Y : PlaneSet := {l,m}
  have rejected : incidenceFun singerLines3 {p} Y = false := by
    apply decide_eq_false_iff_not.mpr
    rintro ⟨q, hq, k, hk, inc⟩
    obtain rfl := Finset.mem_singleton.mp hq
    simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact missL inc
    · exact missM inc
  have signal : wireValue C (26+j) {p} Y = true := (signalOperands C ao valid andOp {p} Y).mpr (by
    intro b
    fin_cases b
    · exact rawLineActive C left (by simp [Y])
    · exact rawLineActive C right (by simp [Y]))
  have accepted : C.eval (incidenceInput {p} Y) = true := by
    change wireValue C C.output {p} Y = true
    rwa [output]
  rw [computes, rejected] at accepted
  exact Bool.false_ne_true accepted

theorem dropAndOutputWithPointOperand (C : Circuit) (ao : IsAO2 26 C)
    (computes : ComputesIncidence singerLines3 C) (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2)
    {j : ℕ} (valid : j < C.gates.length) (output : C.output = 26+j)
    (andOp : (gateAt C j).op = GateOp.and) (b : Fin 2)
    (zero : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (opnd C j b) 0 = 0) :
    ∃ D : Circuit, D.size < C.size ∧ Monotone2 D ∧
      ComputesIncidence singerLines3 D ∧ HasLineDegree 26 (Finset.Ico 13 26) D 2 := by
  let w := opnd C j (1-b)
  have earlier : w < 26+j := opndBound ao valid (1-b)
  have before : w < 26+C.gates.length := by omega
  have mono : Monotone2 C := fun g hg => ⟨ao.1 g hg, (ao.2.2 g hg).le⟩
  have wDegree := degreeOfOperand C 26 (Finset.Ico 13 26) valid earlier
    (by simpa only [gateAt_eq valid] using opndMem ao valid (1-b))
  have wBound : (C.lineDegrees 26 (Finset.Ico 13 26)).getD w 0 ≤ 2 := by
    apply wDegree.trans
    rw [← output]
    exact bound
  have roots (X Y : PlaneSet) : C.eval (incidenceInput X Y) = true ↔
      ∀ side : Fin 2, val C (incidenceInput X Y) (opnd C j side) = true := by
    change wireValue C C.output X Y = true ↔ _
    rw [output]
    exact signalOperands C ao valid andOp X Y
  have pointSide (X Y : PlaneSet) (nonempty : X.Nonempty) :
      val C (incidenceInput X Y) (opnd C j b) = true := by
    obtain ⟨p, mem⟩ := nonempty
    have diagTrue : C.eval (incidenceInput {p} {p}) = true := by rw [computes]; simp [incidenceFun, diagonal]
    have active := (roots {p} {p}).mp diagTrue b
    have cutoff := opndBound ao valid b
    have same := zeroDegreeIgnoresLines C ao {p} {p} Y (opnd C j b) (by omega) zero
    have on : val C (incidenceInput {p} Y) (opnd C j b) = true := same.symm.trans active
    exact pointMonotone C mono (Finset.singleton_subset_iff.mpr mem) Y _ on
  have both (X Y : PlaneSet) (nonempty : X.Nonempty) (active : val C (incidenceInput X Y) w = true) :
      C.eval (incidenceInput X Y) = true := by
    apply (roots X Y).mpr
    intro side
    have pt := pointSide X Y nonempty
    fin_cases b <;> fin_cases side <;> first | exact pt | exact active
  have noPoints (Y : PlaneSet) : val C (incidenceInput (∅ : PlaneSet) Y) w = false := by
    apply Bool.eq_false_of_not_eq_true
    intro on
    obtain ⟨Z, _, cards, holds⟩ := acceptedOnFewLines C ao ∅ w before Y on
    obtain ⟨p, avoid⟩ := missesSmallSet Z (cards.trans wBound)
    have onP := pointMonotone C mono (Finset.empty_subset ({p} : PlaneSet)) Z w holds
    have outputTrue := both {p} Z (Finset.singleton_nonempty p) onP
    have outputFalse : incidenceFun singerLines3 {p} Z = false := by
      apply decide_eq_false_iff_not.mpr
      rintro ⟨q, hq, l, hl, inc⟩
      rw [Finset.mem_singleton.mp hq] at inc
      exact avoid l hl inc
    rw [computes, outputFalse] at outputTrue
    exact Bool.false_ne_true outputTrue
  have same (X Y : PlaneSet) : C.eval (incidenceInput X Y) = val C (incidenceInput X Y) w := by
    by_cases active : val C (incidenceInput X Y) w = true
    · have nonempty : X.Nonempty := by
        by_contra! empty
        rw [empty, noPoints] at active
        exact Bool.false_ne_true active
      exact (both X Y nonempty active).trans active.symm
    · have off : C.eval (incidenceInput X Y) = false := by
        apply Bool.eq_false_of_not_eq_true
        intro h
        exact active ((roots X Y).mp h (1-b))
      exact off.trans (Bool.eq_false_of_not_eq_true active).symm
  let D : Circuit := ⟨C.gates.take j, w⟩
  have shorter : D.size < C.size := by
    change (C.gates.take j).length < C.gates.length
    simpa [Nat.min_eq_left valid.le] using valid
  have monoD : Monotone2 D := fun g hg => mono g (List.mem_of_mem_take hg)
  have degreeD : HasLineDegree 26 (Finset.Ico 13 26) D 2 := by
    change D.lineDeg 26 (Finset.Ico 13 26) ≤ 2
    rw [prefixLineDegree C 26 (Finset.Ico 13 26) j w valid.le earlier]
    exact wBound
  refine ⟨D, shorter, monoD, ?_, degreeD⟩
  intro X Y
  have length : (incidenceInput X Y).length = 26 := by simp [incidenceInput]
  change (wiresFrom (C.gates.take j) (incidenceInput X Y)).getD w false = _
  rw [getD_wiresFrom_take _ _ _ _ valid.le, length, ite_eq_left earlier]
  exact (same X Y).symm.trans (computes X Y)

#print axioms dropAndOutputWithPointOperand
#print axioms rootAndOneOperandWithoutRawLines

end PG3RootAnd

namespace PG3ReducedAlias

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_5869 (gateAt_eq val)
open PG3RawLineContext PG3NormalizedLeaf PG3PointOnlyGate PG3EssentialPair PG3SilentDegree PG3CopyLine PG3EssentialOr
open PG3LiveDegree PG3RootAnd PG3AndCount PG3TwoPointDisjunction PG3SilentGate

theorem lowerFromRestrictedDirty
    (exception : ∀ C : Circuit, IsAO2 26 C → (∀ g ∈ C.gates, g.inputs.Nodup) →
      ComputesIncidence singerLines3 C → C.lineDeg 26 (Finset.Ico 13 26) = 2 →
      C.output + 1 = 26 + C.size → C.size ≤ 63 → leafDirty C →
      (∀ j < C.gates.length, ∃ p l : Fin 13, p ∈ singerLines3 l ∧ offValue C (26+j) {p} {l} = false) →
      (∀ j < C.gates.length, (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 ≤ 2) →
      (∀ j < C.gates.length, C.output = 26+j → (gateAt C j).op = GateOp.and →
        (∀ b : Fin 2, 0 < (C.lineDegrees 26 (Finset.Ico 13 26)).getD (opnd C j b) 0) ∧
        (rawLineSupport C (opnd C j 0) = ∅ ∨ rawLineSupport C (opnd C j 1) = ∅)) →
      (∀ j < C.gates.length, (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2 →
        wireValue C (26+j) Finset.univ ∅ = false) →
      (∀ j < C.gates.length, (gateAt C j).op = GateOp.and →
        (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 0 → 3 ≤ (essentialPoints C j).card) →
      (∀ j < C.gates.length, (gateAt C j).op = GateOp.or → ∀ w ∈ (gateAt C j).inputs,
        ∃ p l : Fin 13, p ∈ singerLines3 l ∧ offValue C (26+j) {p} {l} = false ∧ wireValue C w {p} {l} = false) →
      (∀ j < C.gates.length, (gateAt C j).op = GateOp.and →
        (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2 →
        (∀ b p l, p ∈ singerLines3 l → offValue C (26+j) {p} {l} = false →
          val C (incidenceInput {p} {l}) (opnd C j b) = true →
          l ∈ rawLineSupport C (opnd C j b)) →
        2 ≤ (rawLineSupport C (opnd C j 0) ∩ rawLineSupport C (opnd C j 1)).card) →
      False) :
    ∀ C : Circuit, Monotone2 C → ComputesIncidence singerLines3 C →
      HasLineDegree 26 (Finset.Ico 13 26) C 2 → 64 ≤ C.size := by
  apply PG3Minimal.lowerWithoutRedundantOrAliasGates PEqualNP.Outside.L_meta_17597
  intro C ao distinct computes degree rooted essential noCopy smaller fewerAnd
  by_cases dirty : leafDirty C
  · by_contra! small
    have mono : Monotone2 C := fun g hg => ⟨ao.1 g hg, (ao.2.2 g hg).le⟩
    have bound : HasLineDegree 26 (Finset.Ico 13 26) C 2 := degree.le
    have needed (j : ℕ) (valid : j < C.gates.length) := essentialIncidentPair C mono computes j (essential j valid)
    have outputValid : C.output < 26+C.gates.length := by
      change C.output < 26+C.size
      omega
    refine exception C ao distinct computes degree rooted (by omega) dirty needed ?_ ?_ ?_ ?_ ?_ ?_
    · intro j valid
      exact essentialGateDegree C ao bound outputValid j (needed j valid) computes
    · intro j valid out andOp
      refine ⟨?_, rootAndOneOperandWithoutRawLines C ao computes valid out andOp⟩
      intro b
      by_contra! zero
      obtain ⟨D, size, monoD, calcD, degreeD⟩ := dropAndOutputWithPointOperand C ao computes bound valid out andOp b
        (Nat.eq_zero_of_le_zero zero)
      have lower := smaller D size monoD calcD degreeD
      omega
    · intro j valid gateDegree
      by_contra! allPoints
      exact essential j valid (degreeTwoPointOnlySilent C ao.1 computes gateDegree bound
        (Bool.eq_true_of_not_eq_false allPoints))
    · intro j valid andOp zero
      by_contra! few
      obtain ⟨p, q, same, lessDegree⟩ := replaceAndWithAtMostTwoEssentialPoints C ao computes valid zero (needed j valid) (by omega)
      let D := replaceGate C j (pointDisjunction p q)
      have size : D.size = C.size := by simp [D, replaceGate, Circuit.size]
      have count : andCount D < andCount C := pointDisjunctionLosesAnAnd C valid andOp p q
      have monoD : Monotone2 D := replaceMonotone2 C mono j (pointDisjunction p q) (Or.inr rfl) (by simp [pointDisjunction])
      have calcD : ComputesIncidence singerLines3 D := fun X Y => (same X Y).symm.trans (computes X Y)
      have boundD : HasLineDegree 26 (Finset.Ico 13 26) D 2 := lessDegree.trans bound
      have lower := fewerAnd D size count monoD calcD boundD
      omega
    · intro j valid orOp w member
      have earlier := ao.2.1 j valid w member
      have belongs : w ∈ C.gates[j].inputs := by simpa only [gateAt_eq valid] using member
      have order := degreeOfOperand C 26 (Finset.Ico 13 26) valid earlier belongs
      exact essentialOrOperand C ao computes valid orOp member earlier (noCopy j valid w earlier order)
    · intro j valid andOp gateDegree rawSufficient
      by_contra! atMostOne
      obtain ⟨l, copy⟩ := copyLineWhenRawSupportIsSufficient C ao computes valid andOp gateDegree bound
        (needed j valid) rawSufficient (by omega)
      let w : Fin 26 := Fin.natAdd 13 l
      have earlier : w.val < 26+j := by have := w.isLt; omega
      have order : (C.lineDegrees 26 (Finset.Ico 13 26)).getD w.val 0 ≤
          (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 := by
        rw [gateDegree, degreeOfRawInput C 26 (Finset.Ico 13 26) w.isLt]
        split <;> decide
      exact noCopy j valid w.val earlier order copy
  · exact normalizedCleanLower C ao computes dirty

#print axioms lowerFromRestrictedDirty

end PG3ReducedAlias

namespace PG3LineTrace

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover
open PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership PEqualNP.TopForm
open PEqualNP.CleanedNonEdge (OrReaches)
open PEqualNP.Outside.L_meta_5869 (gateAt_mem val operand_trace opndBound orStep_le reach_mem_orIn reach_orReaches
  orReaches_reach orStep_up)
open PG3RawLineContext PG3SilentGate PG3CopyLine PG3ZeroDegree

private theorem pairIsIncidence : ∀ p l : Fin 13,
    List.ofFn (pairInput (Fin.castAdd 13 p) (Fin.natAdd 13 l)) = incidenceInput {p} {l} := by
  decide +kernel

theorem traceWithoutRawLine (C : Circuit) (ao : IsAO2 26 C) {j : ℕ} (valid : j < C.gates.length)
    (b : Fin 2) (p l : Fin 13) (on : val C (incidenceInput {p} {l}) (opnd C j b) = true)
    (noLine : l ∉ rawLineSupport C (opnd C j b)) :
    Fin.castAdd 13 p ∈ orIn 26 C (opnd C j b) ∨
      ∃ a < j, (gateAt C a).op = GateOp.and ∧ OrReaches 26 C (opnd C j b) a ∧
        val C (incidenceInput {p} {l}) (26+a) = true := by
  rw [← pairIsIncidence] at on
  rcases operand_trace (Fin.castAdd 13 p) (Fin.natAdd 13 l) _ on with raw | earlier
  · obtain ⟨input, same, trace⟩ := raw
    have leaf := reach_mem_orIn input trace
    rcases same with rfl | rfl
    · exact Or.inl leaf
    · exact (noLine (Finset.mem_filter.mpr ⟨Finset.mem_univ _, leaf⟩)).elim
  · obtain ⟨a, existsGate, notOr, path, active⟩ := earlier
    have index := orStep_le path
    have bound := opndBound ao valid b
    have andOp := (ao.1 _ (gateAt_mem existsGate)).resolve_right notOr
    exact Or.inr ⟨a, by omega, andOp, reach_orReaches path a rfl existsGate, by simpa only [pairIsIncidence] using active⟩

theorem requiredTraceBeyondSharedLine (C : Circuit) (ao : IsAO2 26 C)
    (computes : ComputesIncidence singerLines3 C) {j : ℕ} (valid : j < C.gates.length)
    (andOp : (gateAt C j).op = GateOp.and)
    (degree : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2)
    (essential : ∃ p l : Fin 13, p ∈ singerLines3 l ∧ offValue C (26+j) {p} {l} = false)
    (fewShared : (rawLineSupport C (opnd C j 0) ∩ rawLineSupport C (opnd C j 1)).card ≤ 1)
    (noCopy : ∀ l : Fin 13, ¬ ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) =
      (replaceGate C j (copyLine l)).eval (incidenceInput X Y)) :
    ∃ p l : Fin 13, p ∈ singerLines3 l ∧ offValue C (26+j) {p} {l} = false ∧
      ∃ b : Fin 2, l ∉ rawLineSupport C (opnd C j b) ∧
        (Fin.castAdd 13 p ∈ orIn 26 C (opnd C j b) ∨
          ∃ a < j, (gateAt C a).op = GateOp.and ∧ OrReaches 26 C (opnd C j b) a ∧
            val C (incidenceInput {p} {l}) (26+a) = true) := by
  by_contra absent
  have allRaw (b : Fin 2) (p l : Fin 13) (incident : p ∈ singerLines3 l)
      (off : offValue C (26+j) {p} {l} = false)
      (on : val C (incidenceInput {p} {l}) (opnd C j b) = true) : l ∈ rawLineSupport C (opnd C j b) := by
    by_contra missing
    exact absent ⟨p, l, incident, off, b, missing, traceWithoutRawLine C ao valid b p l on missing⟩
  obtain ⟨l, same⟩ := copyLineWhenRawSupportIsSufficient C ao computes valid andOp degree bound essential allRaw fewShared
  exact noCopy l same

theorem safeOperandNeedsEarlierLineGate (C : Circuit) (ao : IsAO2 26 C) {j : ℕ} (valid : j < C.gates.length)
    (b : Fin 2) (p l : Fin 13)
    (safe : ∀ Y : PlaneSet, incidenceFun singerLines3 {p} Y = false →
      val C (incidenceInput {p} Y) (opnd C j b) = false)
    (active : val C (incidenceInput {p} {l}) (opnd C j b) = true)
    (noLine : l ∉ rawLineSupport C (opnd C j b)) (noPoint : Fin.castAdd 13 p ∉ orIn 26 C (opnd C j b)) :
    ∃ a < j, (gateAt C a).op = GateOp.and ∧ OrReaches 26 C (opnd C j b) a ∧
      val C (incidenceInput {p} {l}) (26+a) = true ∧
      0 < (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+a) 0 := by
  obtain ⟨a, earlier, andOp, path, on⟩ := (traceWithoutRawLine C ao valid b p l active noLine).resolve_left noPoint
  refine ⟨a, earlier, andOp, path, on, ?_⟩
  by_contra! zero
  have witness := orReaches_reach a _ path
  have same := zeroDegreeIgnoresLines C ao {p} {l} ∅ (26+a) (by have := witness.2; omega)
    (Nat.eq_zero_of_le_zero zero)
  have pointOnly : val C (incidenceInput {p} (∅ : PlaneSet)) (26+a) = true := same.symm.trans on
  have len : (incidenceInput {p} (∅ : PlaneSet)).length = 26 := by simp [incidenceInput]
  have operandOn := orStep_up len witness.1 pointOnly
  have noEdge : incidenceFun singerLines3 {p} (∅ : PlaneSet) = false := by simp [incidenceFun]
  exact Bool.false_ne_true ((safe ∅ noEdge).symm.trans operandOn)

#print axioms traceWithoutRawLine
#print axioms requiredTraceBeyondSharedLine
#print axioms safeOperandNeedsEarlierLineGate

end PG3LineTrace

namespace PG3PointLineCross

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_5869 (val reach_var_val mem_orIn_reach)
open PEqualNP.Outside.L_meta_19026_clean
open PG3RawLineContext PG3PointOnlyGate

def rawPointSupport (C : Circuit) (w : ℕ) : PlaneSet :=
  Finset.univ.filter fun p => Fin.castAdd 13 p ∈ orIn 26 C w

theorem rawPointActive (C : Circuit) {w : ℕ} {X Y : PlaneSet} {p : Fin 13}
    (leaf : p ∈ rawPointSupport C w) (on : p ∈ X) : val C (incidenceInput X Y) w = true := by
  have hu := (Finset.mem_filter.mp leaf).2
  rw [← incidenceBits_eq X Y]
  exact reach_var_val (incidenceBits X Y) w _ (mem_orIn_reach _ hu)
    ((incidenceBits_point X Y p).trans (decide_eq_true on))

theorem activeCrossIncident (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    {j : ℕ} (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    {context : PlaneSet → Bool}
    (decompose : ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) =
      (offValue C (26+j) X Y || (wireValue C (26+j) X Y && context X)))
    (pointSide : Fin 2) (p l : Fin 13) (active : context {p} = true)
    (point : p ∈ rawPointSupport C (opnd C j pointSide))
    (line : l ∈ rawLineSupport C (opnd C j (1-pointSide))) : p ∈ singerLines3 l := by
  have pt := rawPointActive C (X := ({p} : PlaneSet)) (Y := ({l} : PlaneSet)) point (by simp)
  have ln := rawLineActive C (X := ({p} : PlaneSet)) (Y := ({l} : PlaneSet)) line (by simp)
  have on : wireValue C (26+j) {p} {l} = true := by
    apply (signalOperands C ao valid andOp {p} {l}).mpr
    fin_cases pointSide <;> intro b <;> fin_cases b <;> first | exact pt | exact ln
  have accepted := decompose {p} {l}
  rw [on, active, Bool.and_self, Bool.or_true, computes] at accepted
  simpa [incidenceFun] using accepted

private theorem pointLineNoRectangle : ∀ p q l m : Fin 13, p ≠ q → l ≠ m →
    ¬(p ∈ singerLines3 l ∧ p ∈ singerLines3 m ∧ q ∈ singerLines3 l ∧ q ∈ singerLines3 m) := by decide +kernel

theorem activeCrossStar (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    {j : ℕ} (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    {context : PlaneSet → Bool}
    (decompose : ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) =
      (offValue C (26+j) X Y || (wireValue C (26+j) X Y && context X))) (b : Fin 2) :
    ((rawPointSupport C (opnd C j b)).filter (fun p => context {p} = true)).card ≤ 1 ∨
      (rawLineSupport C (opnd C j (1-b))).card ≤ 1 := by
  by_contra! tooMany
  obtain ⟨p, hp, q, hq, pq⟩ := Finset.one_lt_card.mp tooMany.1
  obtain ⟨l, hl, m, hm, lm⟩ := Finset.one_lt_card.mp tooMany.2
  have pData := Finset.mem_filter.mp hp
  have qData := Finset.mem_filter.mp hq
  have incident (r s : Fin 13) (pHit : r ∈ rawPointSupport C (opnd C j b))
      (active : context {r} = true) (line : s ∈ rawLineSupport C (opnd C j (1-b))) :=
    activeCrossIncident C ao computes valid andOp decompose b r s active pHit line
  exact pointLineNoRectangle p q l m pq lm
    ⟨incident p l pData.1 pData.2 hl, incident p m pData.1 pData.2 hm,
     incident q l qData.1 qData.2 hl, incident q m qData.1 qData.2 hm⟩

theorem essentialAndHasPointlessOperand (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    {j : ℕ} (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    (degree : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2)
    (essential : ¬ ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) = offValue C (26+j) X Y) :
    rawPointSupport C (opnd C j 0) = ∅ ∨ rawPointSupport C (opnd C j 1) = ∅ := by
  by_contra! both
  obtain ⟨p, hp⟩ := both.1
  obtain ⟨q, hq⟩ := both.2
  apply essential (pointOnlyContextSilent C ao computes valid andOp degree bound ?_)
  intro b
  fin_cases b
  · exact rawPointActive C hp (Finset.mem_univ p)
  · exact rawPointActive C hq (Finset.mem_univ q)

#print axioms activeCrossIncident
#print axioms activeCrossStar
#print axioms essentialAndHasPointlessOperand

end PG3PointLineCross

namespace PG3EnabledPath

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_19026_clean PEqualNP.Outside.L_meta_19026_context
open PEqualNP.Outside.L_meta_5869 (gateAt_eq val val_or val_and)
open PG3RawLineContext PG3SilentGate PG3SilentDegree PG3LiveDegree PG3EssentialPair PG3ZeroDegree

def EnabledStep (C : Circuit) (X Y : PlaneSet) (parent child : ℕ) : Prop :=
  ∃ j, ∃ valid : j < C.gates.length, parent = 26+j ∧ child ∈ C.gates[j].inputs ∧
    (C.gates[j].op = GateOp.or ∨ C.gates[j].op = GateOp.and ∧
      ∀ w ∈ C.gates[j].inputs, wireValue C w X Y = true)

private theorem earlierOperand (C : Circuit) (ao : IsAO2 26 C) {j w : ℕ} (valid : j < C.gates.length)
    (member : w ∈ C.gates[j].inputs) : w < 26+j :=
  ao.2.1 j valid w (by simpa only [gateAt_eq valid] using member)

private theorem pathIndex (C : Circuit) (ao : IsAO2 26 C) (X Y : PlaneSet) {parent endWire : ℕ}
    (path : Relation.ReflTransGen (EnabledStep C X Y) parent endWire) : endWire ≤ parent := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head step _ ih =>
    obtain ⟨j, valid, rfl, member, _⟩ := step
    exact ih.trans (earlierOperand C ao valid member).le

private theorem pathDegree (C : Circuit) (ao : IsAO2 26 C) (X Y : PlaneSet) {parent endWire : ℕ}
    (path : Relation.ReflTransGen (EnabledStep C X Y) parent endWire) :
    (C.lineDegrees 26 (Finset.Ico 13 26)).getD endWire 0 ≤
      (C.lineDegrees 26 (Finset.Ico 13 26)).getD parent 0 := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head step _ ih =>
    obtain ⟨j, valid, rfl, member, _⟩ := step
    exact ih.trans (degreeOfOperand C 26 (Finset.Ico 13 26) valid (earlierOperand C ao valid member) member)

private def trueGate : Gate := ⟨GateOp.and, []⟩

theorem offValueWithoutLines (C : Circuit) (mono : Monotone2 C) (computes : ComputesIncidence singerLines3 C)
    (j : ℕ) (X : PlaneSet) : offValue C (26+j) X ∅ = false := by
  apply Bool.eq_false_of_not_eq_true
  intro on
  have impossible := disabledBelow C mono j X ∅ ((disableEval C j X ∅).trans on)
  rw [computes] at impossible
  simp [incidenceFun] at impossible

def enabledSingletons (C : Circuit) (j : ℕ) : PlaneSet :=
  Finset.univ.filter fun p : Fin 13 =>
    (overrideWires (26+j) true (incidenceInput {p} (∅ : PlaneSet)) C.gates).getD C.output false = true

theorem enabledSingletons_eq (C : Circuit) (mono : Monotone2 C) (computes : ComputesIncidence singerLines3 C)
    (j : ℕ) (context : PlaneSet → Bool)
    (override : ∀ X Y : PlaneSet, ∀ z : Bool,
      (overrideWires (26+j) z (incidenceInput X Y) C.gates).getD C.output false =
        (offValue C (26+j) X Y || (z && context X))) :
    enabledSingletons C j = Finset.univ.filter (fun p : Fin 13 => context {p} = true) := by
  ext p
  simp only [enabledSingletons, Finset.mem_filter, Finset.mem_univ, true_and, override,
    offValueWithoutLines C mono computes j, Bool.false_or, Bool.true_and]

private theorem contextActivatedAtEmpty (C : Circuit) (ao : IsAO2 26 C) {j : ℕ} (valid : j < C.gates.length)
    (degree : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2) (X Y : PlaneSet)
    {parent : ℕ} (path : Relation.ReflTransGen (EnabledStep C X Y) parent (26+j))
    (bound : (C.lineDegrees 26 (Finset.Ico 13 26)).getD parent 0 ≤ 2) :
    wireValue (replaceGate C j trueGate) parent X ∅ = true := by
  let D := replaceGate C j trueGate
  let d := C.lineDegrees 26 (Finset.Ico 13 26)
  have length : D.gates.length = C.gates.length := by simp [D, replaceGate]
  have inputLength : (incidenceInput X (∅ : PlaneSet)).length = 26 := by simp [incidenceInput]
  have high : 0 < d.getD (26+j) 0 := by
    change 0 < (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0
    rw [degree]
    decide
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have validD : j < D.gates.length := by omega
    change (wiresFrom D.gates (incidenceInput X (∅ : PlaneSet))).getD (26+j) false = true
    rw [← inputLength, getD_wiresFrom_gate _ _ _ validD]
    simp [D, replaceGate, trueGate, GateOp.eval]
  | @head parent child step rest ih =>
    obtain ⟨k, hk, rfl, member, operation⟩ := step
    change d.getD (26+k) 0 ≤ 2 at bound
    have earlier : child < 26+k := earlierOperand C ao hk member
    have childDegree := degreeOfOperand C 26 (Finset.Ico 13 26) hk earlier member
    have pathLower := pathDegree C ao X Y rest
    have childTwo : d.getD child 0 = 2 := by
      change d.getD (26+j) 0 = 2 at degree
      change d.getD child 0 ≤ d.getD (26+k) 0 at childDegree
      change d.getD (26+j) 0 ≤ d.getD child 0 at pathLower
      change d.getD (26+k) 0 ≤ 2 at bound
      omega
    have order := pathIndex C ao X Y rest
    have different : k ≠ j := by omega
    have validD : k < D.gates.length := by omega
    have same : gateAt D k = C.gates[k] := by
      rw [gateAt_eq validD]
      exact List.getElem_set_of_ne (Ne.symm different) trueGate validD
    have onChild : wireValue D child X ∅ = true := ih (by
      change d.getD child 0 ≤ 2
      omega)
    change val D (incidenceInput X (∅ : PlaneSet)) (26+k) = true
    rcases operation with orOp | ⟨andOp, on⟩
    · exact (val_or inputLength validD (by rw [same, orOp])).mpr
        ⟨child, by rw [same]; exact member, earlier, onChild⟩
    · apply (val_and inputLength validD (by rw [same, andOp])).mpr
      intro u hu
      rw [same] at hu
      have prior := earlierOperand C ao hk hu
      refine ⟨prior, ?_⟩
      by_cases isChild : u = child
      · subst u
        exact onChild
      · have len : C.gates[k].inputs.length = 2 := ao.2.2 _ (List.getElem_mem hk)
        obtain ⟨a, b, inputs⟩ := List.length_eq_two.mp len
        have sum := degreeWithEarlierOperands C 26 (Finset.Ico 13 26) hk (fun i hi => earlierOperand C ao hk hi)
        change d.getD (26+k) 0 = C.gates[k].lineDegree d at sum
        simp only [Gate.lineDegree, andOp, ite_true, inputs, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Nat.add_zero] at sum
        have zero : d.getD u 0 = 0 := by
          rw [inputs] at member hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member hu
          rcases member with eq | eq <;> rcases hu with eq' | eq' <;> rw [eq] at childTwo isChild <;>
            rw [eq'] at isChild ⊢ <;> omega
        change wireValue D u X ∅ = true
        have unchanged := lowDegreeWireUnchanged C ao j 0 trueGate high X ∅ u (by omega) zero.le
        unfold PG3RawLineContext.wireValue
        rw [unchanged]
        exact (zeroDegreeIgnoresLines C ao X ∅ Y u (by omega) zero).trans (on u hu)

theorem enabledDegreeTwoContext (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    {j : ℕ} (valid : j < C.gates.length) (degree : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2) (context : PlaneSet → Bool)
    (override : ∀ X Y : PlaneSet, ∀ z : Bool,
      (overrideWires (26+j) z (incidenceInput X Y) C.gates).getD C.output false =
        (offValue C (26+j) X Y || (z && context X)))
    (X Y : PlaneSet) (path : Relation.ReflTransGen (EnabledStep C X Y) C.output (26+j)) : context X = true := by
  have mono : Monotone2 C := fun gate mem => ⟨ao.1 gate mem, (ao.2.2 gate mem).le⟩
  have accepted := contextActivatedAtEmpty C ao valid degree X Y path bound
  change (replaceGate C j trueGate).eval (incidenceInput X (∅ : PlaneSet)) = true at accepted
  rw [replaceGateEval C j trueGate valid (by simp [trueGate]),
    show trueGate.op.eval (trueGate.inputs.map fun w => wireValue C w X ∅) = true from rfl,
    override] at accepted
  have off := offValueWithoutLines C mono computes j X
  simpa only [off, Bool.false_or, Bool.true_and] using accepted

#print axioms enabledDegreeTwoContext
#print axioms enabledSingletons_eq

end PG3EnabledPath

namespace PG3CoverExceptions

open PEqualNP.Outside.L_meta_19026_clean

private def certificate {n : ℕ} (k N : ℕ) (S extra : ℕ → Finset (Fin n)) (a b : ℕ → ℕ)
    (A exceptional : ℕ → Bool) (ha : ∀ w, k ≤ w → w < N → a w < w)
    (hb : ∀ w, k ≤ w → w < N → b w < w) (w : ℕ) : Finset (Fin n) :=
  if (S w).card ≤ 1 then
    if _hw : k ≤ w ∧ w < N then
      if A w then
        if exceptional w = true ∧ 1 < (S (a w)).card ∧ 1 < (S (b w)).card then extra w
        else if (S (a w)).card ≤ 1 then certificate k N S extra a b A exceptional ha hb (a w)
        else certificate k N S extra a b A exceptional ha hb (b w)
      else certificate k N S extra a b A exceptional ha hb (a w) ∪
        certificate k N S extra a b A exceptional ha hb (b w)
    else S w
  else ∅
termination_by w
decreasing_by all_goals first | exact ha _ _hw.1 _hw.2 | exact hb _ _hw.1 _hw.2

theorem coverHalfWithExceptions (n k N r : ℕ) (G : SimpleGraph (Fin n))
    (S extra : ℕ → Finset (Fin n)) (H : ℕ → Fin n → Fin n → Prop) (a b : ℕ → ℕ)
    (A exceptional : ℕ → Bool) (hr : r < N) (hrS : S r = ∅)
    (demand : ∀ u v, G.Adj u v → H r u v)
    (inputHit : ∀ w u v, w < k → H w u v → u ∈ S w ∨ v ∈ S w)
    (ha : ∀ w, k ≤ w → w < N → a w < w) (hb : ∀ w, k ≤ w → w < N → b w < w)
    (orSupport : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (orHit : ∀ w u v, k ≤ w → w < N → A w = false → H w u v → H (a w) u v ∨ H (b w) u v)
    (andHit : ∀ w u v, k ≤ w → w < N → A w = true → H w u v → H (a w) u v ∧ H (b w) u v)
    (singleSide : ∀ w, k ≤ w → w < N → A w = true → exceptional w = false →
      (S (a w)).card ≤ 1 ∨ (S (b w)).card ≤ 1)
    (extraHit : ∀ w u v, k ≤ w → w < N → A w = true → exceptional w = true →
      1 < (S (a w)).card → 1 < (S (b w)).card → H w u v →
      u ∈ extra w ∨ v ∈ extra w)
    (extraSize : ∀ w, k ≤ w → w < N → A w = true → exceptional w = true →
      1 < (S (a w)).card → 1 < (S (b w)).card → (extra w).card ≤ 2)
    (inputWire : Fin n → ℕ) (inputW : ∀ v, inputWire v < k) (inputS : ∀ v, S (inputWire v) = {v}) :
    ∃ T : Finset (Fin n), (∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T) ∧
      T.card ≤ 1 + ((Finset.range N).filter (fun w => k ≤ w ∧
        ((A w = false ∧ (S w).card ≤ 1) ∨ (A w = true ∧ exceptional w = true ∧ 1 < (extra w).card)))).card := by
  let f := certificate k N S extra a b A exceptional ha hb
  let B := (Finset.range N).filter (fun w => k ≤ w ∧
    ((A w = false ∧ (S w).card ≤ 1) ∨ (A w = true ∧ exceptional w = true ∧ 1 < (extra w).card)))
  have formula (w : ℕ) : f w = if (S w).card ≤ 1 then
      if k ≤ w ∧ w < N then
        if A w then
          if exceptional w = true ∧ 1 < (S (a w)).card ∧ 1 < (S (b w)).card then extra w
          else if (S (a w)).card ≤ 1 then f (a w) else f (b w)
        else f (a w) ∪ f (b w)
      else S w
    else ∅ := by exact certificate.eq_1 ..
  have smallRight (w : ℕ) (lo : k ≤ w) (hi : w < N) (op : A w = true)
      (noExtra : ¬ (exceptional w = true ∧ 1 < (S (a w)).card ∧ 1 < (S (b w)).card))
      (leftLarge : ¬ (S (a w)).card ≤ 1) : (S (b w)).card ≤ 1 := by
    cases ex : exceptional w with
    | false => exact (singleSide w lo hi op ex).resolve_left leftLarge
    | true => exact Nat.le_of_not_gt (fun rightLarge => noExtra ⟨ex, Nat.lt_of_not_ge leftLarge, rightLarge⟩)
  have covers : ∀ w, w < N → (S w).card ≤ 1 → ∀ u v, H w u v → u ∈ f w ∨ v ∈ f w := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro wh small u v h
      rw [formula, ite_eq_left small]
      by_cases lo : k ≤ w
      · rw [ite_eq_left ⟨lo, wh⟩]
        cases op : A w with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have eq := orSupport w lo wh op
          have left : (S (a w)).card ≤ 1 := by
            refine (Finset.card_le_card ?_).trans small
            rw [eq]
            exact Finset.subset_union_left
          have right : (S (b w)).card ≤ 1 := by
            refine (Finset.card_le_card ?_).trans small
            rw [eq]
            exact Finset.subset_union_right
          rcases orHit w u v lo wh op h with new | new
          · have result := ih _ (ha w lo wh) ((ha w lo wh).trans wh) left u v new
            simp only [Finset.mem_union]; tauto
          · have result := ih _ (hb w lo wh) ((hb w lo wh).trans wh) right u v new
            simp only [Finset.mem_union]; tauto
        | true =>
          simp only [ite_true]
          by_cases useExtra : exceptional w = true ∧ 1 < (S (a w)).card ∧ 1 < (S (b w)).card
          · rw [ite_eq_left useExtra]
            exact extraHit w u v lo wh op useExtra.1 useExtra.2.1 useExtra.2.2 h
          · rw [ite_eq_right useExtra]
            have propagate := andHit w u v lo wh op h
            by_cases left : (S (a w)).card ≤ 1
            · rw [ite_eq_left left]
              exact ih _ (ha w lo wh) ((ha w lo wh).trans wh) left u v propagate.1
            · rw [ite_eq_right left]
              exact ih _ (hb w lo wh) ((hb w lo wh).trans wh) (smallRight w lo wh op useExtra left) u v propagate.2
      · rw [ite_eq_right (fun inRange => lo inRange.1)]
        exact inputHit w u v (Nat.lt_of_not_ge lo) h
  refine ⟨f r, fun u v incident => covers r hr (by simp [hrS]) u v (demand u v incident), ?_⟩
  have initial (u : Fin n) : f (inputWire u) = {u} := by
    have earlier := inputW u
    rw [formula, inputS, ite_eq_left (by simp), ite_eq_right (by omega : ¬ (k ≤ inputWire u ∧ inputWire u < N))]
  have bounded (w : ℕ) (large : 1 < (f w).card) :
      (∃ i < w, f w ⊆ f i) ∨ (w ∈ B ∧ ∃ i < w, ∃ j < w, f w ⊆ f i ∪ f j) := by
    have small : (S w).card ≤ 1 := by
      by_contra h
      simp [formula, h] at large
    have valid : k ≤ w ∧ w < N := by
      by_contra h
      simp [formula, small, h] at large
      omega
    have ⟨lo, hi⟩ := valid
    cases op : A w with
    | false =>
      right
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, lo, Or.inl ⟨op, small⟩⟩,
        a w, ha w lo hi, b w, hb w lo hi, ?_⟩
      rw [formula w]
      simp [op, valid, small]
    | true =>
      by_cases useExtra : exceptional w = true ∧ 1 < (S (a w)).card ∧ 1 < (S (b w)).card
      · have eq : f w = extra w := by rw [formula w]; simp only [ite_eq_left small, ite_eq_left valid, op, ite_true, ite_eq_left useExtra]
        have many : 1 < (extra w).card := eq ▸ large
        obtain ⟨p, hp, q, hq, distinct⟩ := Finset.one_lt_card.mp many
        refine Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, lo, Or.inr ⟨op, useExtra.1, many⟩⟩,
          inputWire p, (inputW p).trans_le lo, inputWire q, (inputW q).trans_le lo, ?_⟩
        rw [eq, initial p, initial q]
        have inc : ({p, q} : Finset (Fin n)) ⊆ extra w := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> assumption
        have cards : (extra w).card ≤ ({p, q} : Finset (Fin n)).card := by
          simpa [distinct] using extraSize w lo hi op useExtra.1 useExtra.2.1 useExtra.2.2
        rw [← Finset.eq_of_subset_of_card_le inc cards]
        simp
      · left
        by_cases left : (S (a w)).card ≤ 1
        · refine ⟨a w, ha w lo hi, ?_⟩
          rw [formula w]
          simp [op, valid, small, left, useExtra]
        · refine ⟨b w, hb w lo hi, ?_⟩
          rw [formula w]
          simp [op, valid, small, left, useExtra]
  simpa [B] using dag_union_bound f {r} B bounded

#print axioms coverHalfWithExceptions

end PG3CoverExceptions

namespace PG3EdgeExceptions

open PEqualNP.Outside.L_meta_19026_clean

-- The edge charging argument from the leaf-clean checkpoint, retaining only
-- the conjunctions that can contribute a crossing between raw input leaves.
theorem edgeHalfWithExceptions (n k N : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : ℕ → Finset (Fin n)) (a b : ℕ → ℕ) (A exceptional : ℕ → Bool)
    (hc4 : ∀ a b c d : Fin n, a ≠ c → b ≠ d →
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hsmall : ∀ w < k, (S w).card ≤ 1)
    (hparents : ∀ w, k ≤ w → w < N → a w < w ∧ b w < w)
    (andSmall : ∀ w, k ≤ w → w < N → A w = true → (S w).card ≤ 1)
    (hunion : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (hjoin : ∀ w, k ≤ w → w < N → A w = true → exceptional w = false →
      ∀ u ∈ S (a w), ∀ v ∈ S (b w), G.Adj u v)
    (hside : ∀ w, k ≤ w → w < N → A w = true → exceptional w = false →
      (S (a w)).card ≤ 1 ∨ (S (b w)).card ≤ 1)
    (hcover : ∀ u v, G.Adj u v → ∃ w, k ≤ w ∧ w < N ∧ A w = true ∧ exceptional w = false ∧
      ((u ∈ S (a w) ∧ v ∈ S (b w)) ∨ (v ∈ S (a w) ∧ u ∈ S (b w)))) :
    G.edgeFinset.card ≤
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = true ∧ exceptional w = false)).card +
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ 1 < (S w).card)).card := by
  classical
  cases isEmpty_or_nonempty (Fin n) with
  | inl h =>
    have := h
    have he : G.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem (fun e => isEmptyElim e)
    simp [he]
  | inr hn =>
    let z := Classical.choice hn
    let AS := (Finset.range N).filter (fun w => k ≤ w ∧ A w = true ∧ exceptional w = false)
    let OS := (Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ 1 < (S w).card)
    let adj (c : Fin n) (w : ℕ) := ∀ x ∈ S w, G.Adj c x
    let F (c : Fin n) (w : ℕ) := if w < N ∧ adj c w then S w else ∅
    have pick : ∀ w, ∃ (c : Fin n) (j : ℕ), w ∈ AS →
        ∀ u ∈ S (a w), ∀ v ∈ S (b w),
          (u = c ∧ v ∈ F c j) ∨ (v = c ∧ u ∈ F c j) := by
      intro w
      by_cases hw : w ∈ AS
      · obtain ⟨hN, hk, hA, hex⟩ : w < N ∧ k ≤ w ∧ A w = true ∧ exceptional w = false := by simpa [AS] using hw
        obtain ⟨ha,hb⟩ := hparents w hk hN
        have hJ := hjoin w hk hN hA hex
        rcases hside w hk hN hA hex with h | h
        · by_cases hne : (S (a w)).Nonempty
          · obtain ⟨c,hc⟩ := hne
            have hf : F c (b w) = S (b w) := ite_eq_left ⟨by omega, hJ c hc⟩
            exact ⟨c, b w, fun _ u hu v hv => Or.inl ⟨Finset.card_le_one.mp h u hu c hc, hf ▸ hv⟩⟩
          · exact ⟨z, 0, fun _ u hu => (hne ⟨u,hu⟩).elim⟩
        · by_cases hne : (S (b w)).Nonempty
          · obtain ⟨c,hc⟩ := hne
            have hf : F c (a w) = S (a w) := ite_eq_left ⟨by omega, fun x hx => (hJ x hx c hc).symm⟩
            exact ⟨c, a w, fun _ u hu v hv => Or.inr ⟨Finset.card_le_one.mp h v hv c hc, hf ▸ hu⟩⟩
          · exact ⟨z, 0, fun _ _ _ v hv => (hne ⟨v,hv⟩).elim⟩
      · exact ⟨z, 0, fun h => (hw h).elim⟩
    choose cOf jOf spec using pick
    let oc (w : ℕ) := if h : ∃ c, adj c w then h.choose else z
    have owner_eq (w : ℕ) (c : Fin n) (hbig : 1 < (S w).card) (h : adj c w) : oc w = c := by
      have hex : ∃ c, adj c w := ⟨c,h⟩
      have h' : adj (oc w) w := by simpa [oc, hex] using hex.choose_spec
      by_contra hne
      obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hbig
      exact hc4 (oc w) u c v hne huv ⟨h' u hu, (h u hu).symm, h v hv, (h' v hv).symm⟩
    let R (c : Fin n) := (AS.filter (fun w => cOf w = c)).image jOf
    let B (c : Fin n) := OS.filter (fun w => oc w = c)
    have hlocal (c : Fin n) : ((R c).biUnion (F c)).card ≤ (R c).card + (B c).card := by
      apply dag_union_bound
      intro i hi
      by_cases hgood : i < N ∧ adj c i
      · have hf : F c i = S i := ite_eq_left hgood
        rw [hf] at hi
        have hk : k ≤ i := by by_contra! h; have := hsmall i h; omega
        have hA : A i = false := by
          cases he : A i with
          | false => rfl
          | true => exact (Nat.not_lt_of_ge (andSmall i hk hgood.1 he) hi).elim
        have ⟨ha,hb⟩ := hparents i hk hgood.1
        have hu := hunion i hk hgood.1 hA
        have hfa : F c (a i) = S (a i) := ite_eq_left ⟨by omega,
          fun x hx => hgood.2 x (hu ▸ Finset.mem_union_left _ hx)⟩
        have hfb : F c (b i) = S (b i) := ite_eq_left ⟨by omega,
          fun x hx => hgood.2 x (hu ▸ Finset.mem_union_right _ hx)⟩
        right
        refine ⟨?_, a i, ha, b i, hb, ?_⟩
        · simp [B, OS, hgood.1, hk, hA, hi, owner_eq i c hi hgood.2]
        · rw [hf,hfa,hfb,hu]
      · simp [F,hgood] at hi
    let E (c : Fin n) := ((R c).biUnion (F c)).image (fun x => s(c,x))
    have subset : G.edgeFinset ⊆ Finset.univ.biUnion E := by
      intro e
      induction e using Sym2.inductionOn with
      | _ u v =>
        intro he
        have huv : G.Adj u v := G.mem_edgeFinset.mp he
        obtain ⟨w,hk,hN,hA,hex,how⟩ := hcover u v huv
        have hw : w ∈ AS := by simp [AS,hN,hk,hA,hex]
        have hj : jOf w ∈ R (cOf w) := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw,rfl⟩)
        have member (t : Fin n) (ht : t ∈ F (cOf w) (jOf w)) :
            s(cOf w,t) ∈ Finset.univ.biUnion E :=
          Finset.mem_biUnion.mpr ⟨cOf w, Finset.mem_univ _,
            Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨jOf w,hj,ht⟩)⟩
        rcases how with ⟨hu,hv⟩ | ⟨hv,hu⟩
        · rcases spec w hw u hu v hv with ⟨he,ht⟩ | ⟨he,ht⟩
          · simpa only [he] using member v ht
          · simpa only [he, Sym2.eq_swap] using member u ht
        · rcases spec w hw v hv u hu with ⟨he,ht⟩ | ⟨he,ht⟩
          · simpa only [he, Sym2.eq_swap] using member u ht
          · simpa only [he] using member v ht
    have hrs : (∑ c, (AS.filter (fun w => cOf w = c)).card) = AS.card :=
      (Finset.card_eq_sum_card_fiberwise (f := cOf) (t := Finset.univ) (by simp)).symm
    have hbs : (∑ c, (B c).card) = OS.card :=
      (Finset.card_eq_sum_card_fiberwise (f := oc) (t := Finset.univ) (by simp)).symm
    calc
      G.edgeFinset.card ≤ (Finset.univ.biUnion E).card := Finset.card_le_card subset
      _ ≤ ∑ c, (E c).card := Finset.card_biUnion_le
      _ ≤ ∑ c, ((AS.filter (fun w => cOf w = c)).card + (B c).card) := by
        apply Finset.sum_le_sum
        intro c _
        exact Finset.card_image_le.trans ((hlocal c).trans (Nat.add_le_add_right Finset.card_image_le _))
      _ = _ := by rw [Finset.sum_add_distrib, hrs, hbs]

#print axioms edgeHalfWithExceptions

end PG3EdgeExceptions

namespace PG3LocalBirth

-- The argument from the clean-leaf checkpoint, recording the two operands
-- even when the raw leaf is the same in both.
theorem birthAtTwoInputs (n k N r : ℕ) (S : ℕ → Finset (Fin n))
    (H : ℕ → Fin n → Fin n → Prop) (a b : ℕ → ℕ) (A : ℕ → Bool)
    (x y : Fin n) (hr : r < N) (hxy : H r x y) (hx : x ∉ S r) (hy : y ∉ S r)
    (hinput : ∀ w u v, w < k → H w u v → u ∈ S w ∨ v ∈ S w)
    (ha : ∀ w, k ≤ w → w < N → a w < w)
    (hb : ∀ w, k ≤ w → w < N → b w < w)
    (horS : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (horH : ∀ w u v, k ≤ w → w < N → A w = false → H w u v →
      H (a w) u v ∨ H (b w) u v)
    (handH : ∀ w u v, k ≤ w → w < N → A w = true → H w u v →
      H (a w) u v ∧ H (b w) u v) :
    ∃ w, k ≤ w ∧ w < N ∧ A w = true ∧ H w x y ∧ x ∉ S w ∧ y ∉ S w ∧
      (x ∈ S (a w) ∨ y ∈ S (a w)) ∧ (x ∈ S (b w) ∨ y ∈ S (b w)) := by
  induction r using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hkw : k ≤ w
    · have hia := ha w hkw hr
      have hib := hb w hkw hr
      cases hop : A w with
      | false =>
        have hSw := horS w hkw hr hop
        rw [hSw, Finset.mem_union] at hx hy
        rcases horH w x y hkw hr hop hxy with h | h
        · exact ih _ hia (hia.trans hr) h (fun h => hx (.inl h)) (fun h => hy (.inl h))
        · exact ih _ hib (hib.trans hr) h (fun h => hx (.inr h)) (fun h => hy (.inr h))
      | true =>
        have htrue := handH w x y hkw hr hop hxy
        by_cases hsa : x ∈ S (a w) ∨ y ∈ S (a w)
        · by_cases hsb : x ∈ S (b w) ∨ y ∈ S (b w)
          · exact ⟨w, hkw, hr, hop, hxy, hx, hy, hsa, hsb⟩
          · exact ih _ hib (hib.trans hr) htrue.2 (fun h => hsb (.inl h)) (fun h => hsb (.inr h))
        · exact ih _ hia (hia.trans hr) htrue.1 (fun h => hsa (.inl h)) (fun h => hsa (.inr h))
    · rcases hinput w x y (Nat.lt_of_not_ge hkw) hxy with h | h
      · exact False.elim (hx h)
      · exact False.elim (hy h)

#print axioms birthAtTwoInputs

end PG3LocalBirth

namespace PG3CountExceptions

open PEqualNP.Outside.L_meta_19026_clean PG3CoverExceptions PG3EdgeExceptions PG3LocalBirth

theorem countWithCoverGates (n k N r L : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S extra : ℕ → Finset (Fin n)) (H : ℕ → Fin n → Fin n → Prop) (a b : ℕ → ℕ)
    (A exceptional : ℕ → Bool)
    (noRectangle : ∀ x y z t : Fin n, x ≠ z → y ≠ t → ¬ (G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x))
    (hr : r < N) (rootEmpty : S r = ∅) (rootDemand : ∀ u v, G.Adj u v → H r u v)
    (smallInputs : ∀ w < k, (S w).card ≤ 1)
    (inputHit : ∀ w u v, w < k → H w u v → u ∈ S w ∨ v ∈ S w)
    (ha : ∀ w, k ≤ w → w < N → a w < w) (hb : ∀ w, k ≤ w → w < N → b w < w)
    (orSupport : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (orHit : ∀ w u v, k ≤ w → w < N → A w = false → H w u v → H (a w) u v ∨ H (b w) u v)
    (andHit : ∀ w u v, k ≤ w → w < N → A w = true → H w u v → H (a w) u v ∧ H (b w) u v)
    (andSmall : ∀ w, k ≤ w → w < N → A w = true → (S w).card ≤ 1)
    (ordinaryCross : ∀ w, k ≤ w → w < N → A w = true → exceptional w = false →
      ∀ u ∈ S (a w), ∀ v ∈ S (b w), G.Adj u v)
    (extraNoBirth : ∀ w u v, k ≤ w → w < N → A w = true → exceptional w = true →
      G.Adj u v → H w u v → u ∉ S w → v ∉ S w →
      (u ∈ S (a w) ∨ v ∈ S (a w)) → (u ∈ S (b w) ∨ v ∈ S (b w)) → False)
    (extraHits : ∀ w u v, k ≤ w → w < N → A w = true → exceptional w = true →
      1 < (S (a w)).card → 1 < (S (b w)).card → H w u v →
      u ∈ extra w ∨ v ∈ extra w)
    (extraSize : ∀ w, k ≤ w → w < N → A w = true → exceptional w = true →
      1 < (S (a w)).card → 1 < (S (b w)).card → (extra w).card ≤ 2)
    (inputWire : Fin n → ℕ) (inputW : ∀ v, inputWire v < k) (inputS : ∀ v, S (inputWire v) = {v})
    (total : ((Finset.range N).filter (fun w => k ≤ w)).card ≤ L) :
    ∃ T : Finset (Fin n), (∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T) ∧ G.edgeFinset.card + T.card ≤ L+1 := by
  classical
  have singleSide (w : ℕ) (lo : k ≤ w) (hi : w < N) (op : A w = true) (ex : exceptional w = false) :
      (S (a w)).card ≤ 1 ∨ (S (b w)).card ≤ 1 := by
    by_contra! tooMany
    obtain ⟨x, hx, z, hz, xz⟩ := Finset.one_lt_card.mp tooMany.1
    obtain ⟨y, hy, t, ht, yt⟩ := Finset.one_lt_card.mp tooMany.2
    have cross := ordinaryCross w lo hi op ex
    exact noRectangle x y z t xz yt ⟨cross x hx y hy, (cross z hz y hy).symm, cross z hz t ht, (cross x hx t ht).symm⟩
  have birth u v (edge : G.Adj u v) : ∃ w, k ≤ w ∧ w < N ∧ A w = true ∧ exceptional w = false ∧
      ((u ∈ S (a w) ∧ v ∈ S (b w)) ∨ (v ∈ S (a w) ∧ u ∈ S (b w))) := by
    obtain ⟨w, lo, hi, op, used, noU, noV, left, right⟩ := birthAtTwoInputs n k N r S H a b A u v hr (rootDemand u v edge)
      (by simp [rootEmpty]) (by simp [rootEmpty]) inputHit ha hb orSupport orHit andHit
    have ex : exceptional w = false := Bool.eq_false_of_not_eq_true
      (fun yes => extraNoBirth w u v lo hi op yes edge used noU noV left right)
    refine ⟨w, lo, hi, op, ex, ?_⟩
    have separate (x : Fin n) (l : x ∈ S (a w)) (r : x ∈ S (b w)) : False :=
      G.loopless.irrefl x (ordinaryCross w lo hi op ex x l x r)
    rcases left with leftU | leftV <;> rcases right with rightU | rightV
    · exact (separate u leftU rightU).elim
    · exact Or.inl ⟨leftU, rightV⟩
    · exact Or.inr ⟨leftV, rightU⟩
    · exact (separate v leftV rightV).elim
  have edges := edgeHalfWithExceptions n k N G S a b A exceptional noRectangle smallInputs
    (fun w lo hi => ⟨ha w lo hi, hb w lo hi⟩) andSmall orSupport ordinaryCross singleSide birth
  obtain ⟨T, cover, bound⟩ := coverHalfWithExceptions n k N r G S extra H a b A exceptional hr rootEmpty rootDemand
    inputHit ha hb orSupport orHit andHit singleSide extraHits extraSize inputWire inputW inputS
  let E := (Finset.range N).filter (fun w => k ≤ w ∧ A w = true ∧ exceptional w = false)
  let O := (Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ 1 < (S w).card)
  let B := (Finset.range N).filter (fun w => k ≤ w ∧
    ((A w = false ∧ (S w).card ≤ 1) ∨ (A w = true ∧ exceptional w = true ∧ 1 < (extra w).card)))
  have separate : Disjoint E O := Finset.disjoint_left.mpr (by
    intro w e o
    have eData := (Finset.mem_filter.mp e).2
    have oData := (Finset.mem_filter.mp o).2
    exact Bool.false_ne_true (oData.2.1.symm.trans eData.2.1))
  have separateB : Disjoint (E ∪ O) B := Finset.disjoint_left.mpr (by
    intro w eo bmem
    rcases Finset.mem_union.mp eo with e | o
    · have eData := (Finset.mem_filter.mp e).2
      rcases (Finset.mem_filter.mp bmem).2.2 with bData | bData
      · exact Bool.false_ne_true (bData.1.symm.trans eData.2.1)
      · exact Bool.false_ne_true (eData.2.2.symm.trans bData.2.1)
    · have oData := (Finset.mem_filter.mp o).2
      rcases (Finset.mem_filter.mp bmem).2.2 with bData | bData
      · exact (Nat.not_lt_of_ge bData.2) oData.2.2
      · exact Bool.false_ne_true (oData.2.1.symm.trans bData.1))
  have inside : (E ∪ O) ∪ B ⊆ (Finset.range N).filter (fun w => k ≤ w) := by
    intro w h
    rcases Finset.mem_union.mp h with eo | bm
    · rcases Finset.mem_union.mp eo with e | o
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp e).1, (Finset.mem_filter.mp e).2.1⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp o).1, (Finset.mem_filter.mp o).2.1⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp bm).1, (Finset.mem_filter.mp bm).2.1⟩
  have count := (Finset.card_le_card inside).trans total
  rw [Finset.card_union_of_disjoint separateB, Finset.card_union_of_disjoint separate] at count
  change G.edgeFinset.card ≤ E.card+O.card at edges
  change T.card ≤ 1+B.card at bound
  exact ⟨T, cover, by omega⟩

#print axioms countWithCoverGates

end PG3CountExceptions

namespace PG3DemandModel

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_5869 (binaryInputs gateAt_eq gateAt_mem inputsAsOpnd opndBound opndMem val val_and val_or)
open PEqualNP.Outside.L_meta_5869 (OrStep andRawEmpty mem_orIn_reach orStep_le reach_mem_orIn)
open PEqualNP.Outside.L_meta_19026_clean
open PG3RawLineContext PG3EnabledPath PG3SilentDegree

def support (C : Circuit) (w : ℕ) : Finset (Fin 26) := leaves 26 C.gates (w+1)

def demand (C : Circuit) (w : ℕ) (u v : Fin 26) : Prop :=
  ∃ p l : Fin 13, p ∈ singerLines3 l ∧
    ((u = Fin.castAdd 13 p ∧ v = Fin.natAdd 13 l) ∨ (v = Fin.castAdd 13 p ∧ u = Fin.natAdd 13 l)) ∧
    Relation.ReflTransGen (EnabledStep C {p} {l}) C.output w ∧ wireValue C w {p} {l} = true

theorem operandNumbers (C : Circuit) (ao : IsAO2 26 C) {j : ℕ} (valid : j < C.gates.length) :
    firstWire 26 C.gates (27+j) = opnd C j 0+1 ∧ secondWire 26 C.gates (27+j) = opnd C j 1+1 := by
  have gate : gateAtPos 26 C.gates (27+j) = gateAt C j := by
    simp [gateAtPos, gateAt]
  have index : 27+j-1 = 26+j := by omega
  obtain ⟨a, b, inputs⟩ := binaryInputs ao valid
  have left : a < 26+j := by simpa [opnd, inputs] using opndBound ao valid 0
  have right : b < 26+j := by simpa [opnd, inputs] using opndBound ao valid 1
  constructor
  · simp [firstWire, gate, index, inputs, clampWire, opnd, left]
  · simp [secondWire, gate, index, inputs, clampWire, opnd, right]

theorem modelAndIff (C : Circuit) (ao : IsAO2 26 C) (distinct : ∀ g ∈ C.gates, g.inputs.Nodup)
    {j : ℕ} (valid : j < C.gates.length) : modelAnd 26 C.gates (27+j) = true ↔ (gateAt C j).op = GateOp.and := by
  have gate : gateAtPos 26 C.gates (27+j) = gateAt C j := by simp [gateAtPos, gateAt]
  have operands := operandNumbers C ao valid
  have ne : opnd C j 0 ≠ opnd C j 1 := by
    obtain ⟨a, b, inputs⟩ := binaryInputs ao valid
    simpa [opnd, inputs] using distinct (gateAt C j) (gateAt_mem valid)
  have shifted : opnd C j 0+1 ≠ opnd C j 1+1 := by omega
  unfold modelAnd andPos
  rw [gate, operands.1, operands.2, decide_eq_true shifted, Bool.and_true]
  rcases ao.1 _ (gateAt_mem valid) with andOp | orOp <;> simp [*]

theorem supportOfGate (C : Circuit) (ao : IsAO2 26 C) {j : ℕ} (valid : j < C.gates.length) :
    support C (26+j) = if modelAnd 26 C.gates (27+j) then ∅
      else support C (opnd C j 0) ∪ support C (opnd C j 1) := by
  have operands := operandNumbers C ao valid
  have add : 26+j+1 = 27+j := by omega
  unfold support
  rw [add, leaves_gate _ _ _ (by omega), operands.1, operands.2]

theorem supportEqualsOrIn (C : Circuit) (ao : IsAO2 26 C) (distinct : ∀ g ∈ C.gates, g.inputs.Nodup) :
    ∀ w < 26+C.gates.length, support C w = orIn 26 C w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro available
    by_cases isInput : w < 26
    · rw [support, leaves_input _ _ _ isInput]
      ext u
      constructor
      · intro mem
        simp only [Finset.mem_singleton] at mem
        cases mem
        exact reach_mem_orIn ⟨w, isInput⟩ Relation.ReflTransGen.refl
      · intro mem
        rcases (mem_orIn_reach u mem).cases_head with eq | ⟨child, step, _⟩
        · exact Finset.mem_singleton.mpr (Fin.ext eq.symm)
        · obtain ⟨k, _, idx, _, _, _⟩ := step
          omega
    · obtain ⟨j, rfl⟩ : ∃ j, w = 26+j := ⟨w-26, by omega⟩
      have valid : j < C.gates.length := by omega
      have model := modelAndIff C ao distinct valid
      rcases ao.1 _ (gateAt_mem valid) with andOp | orOp
      · rw [supportOfGate C ao valid, ite_eq_left (model.mpr andOp), andRawEmpty andOp]
      · have notAnd : modelAnd 26 C.gates (27+j) = false :=
          Bool.eq_false_of_not_eq_true (fun h => by have := model.mp h; rw [orOp] at this; cases this)
        rw [supportOfGate C ao valid, ite_eq_right (by simpa using notAnd)]
        have equality (b : Fin 2) : support C (opnd C j b) = orIn 26 C (opnd C j b) :=
          ih _ (opndBound ao valid b) ((opndBound ao valid b).trans available)
        rw [equality 0, equality 1]
        ext u
        simp only [Finset.mem_union]
        constructor
        · intro mem
          have lift (b : Fin 2) (on : u ∈ orIn 26 C (opnd C j b)) : u ∈ orIn 26 C (26+j) :=
            reach_mem_orIn u (Relation.ReflTransGen.head
              ⟨j, valid, rfl, orOp, opndMem ao valid b, opndBound ao valid b⟩ (mem_orIn_reach u on))
          exact mem.elim (lift 0) (lift 1)
        · intro mem
          rcases (mem_orIn_reach u mem).cases_head with eq | ⟨child, step, path⟩
          · have := u.isLt
            omega
          · obtain ⟨k, _, idx, _, belongs, _⟩ := step
            have same : k = j := by omega
            subst k
            obtain ⟨b, rfl⟩ := inputsAsOpnd ao valid belongs
            have on := reach_mem_orIn u path
            fin_cases b
            · exact Or.inl on
            · exact Or.inr on

theorem rawLineSupportCard (C : Circuit) (ao : IsAO2 26 C) (distinct : ∀ g ∈ C.gates, g.inputs.Nodup)
    {w : ℕ} (available : w < 26+C.gates.length)
    (pure : ∀ u ∈ support C w, ∃ l : Fin 13, u = Fin.natAdd 13 l) :
    (support C w).card ≤ (rawLineSupport C w).card := by
  have raw := supportEqualsOrIn C ao distinct w available
  have exactSupport : (rawLineSupport C w).image (Fin.natAdd 13) = support C w := by
    ext u
    constructor
    · intro mem
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp mem
      rw [raw]
      exact (Finset.mem_filter.mp hl).2
    · intro mem
      obtain ⟨l, rfl⟩ := pure u mem
      rw [raw] at mem
      exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem⟩, rfl⟩
  rw [← exactSupport]
  exact Finset.card_image_le

theorem sharedRawLineCard (C : Circuit) (ao : IsAO2 26 C) (distinct : ∀ g ∈ C.gates, g.inputs.Nodup)
    {a b : ℕ} (left : a < 26+C.gates.length) (right : b < 26+C.gates.length)
    (pure : ∀ u ∈ support C a, ∃ l : Fin 13, u = Fin.natAdd 13 l) :
    (support C a ∩ support C b).card ≤ (rawLineSupport C a ∩ rawLineSupport C b).card := by
  have rawA := supportEqualsOrIn C ao distinct a left
  have rawB := supportEqualsOrIn C ao distinct b right
  have exactly : ((rawLineSupport C a ∩ rawLineSupport C b).image (Fin.natAdd 13)) = support C a ∩ support C b := by
    ext u
    constructor
    · intro mem
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp mem
      rw [Finset.mem_inter] at hl ⊢
      rw [rawA, rawB]
      exact ⟨(Finset.mem_filter.mp hl.1).2, (Finset.mem_filter.mp hl.2).2⟩
    · intro mem
      rw [Finset.mem_inter] at mem
      obtain ⟨l, rfl⟩ := pure u mem.1
      have one : l ∈ rawLineSupport C a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rawA ▸ mem.1⟩
      have two : l ∈ rawLineSupport C b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rawB ▸ mem.2⟩
      exact Finset.mem_image.mpr ⟨l, Finset.mem_inter.mpr ⟨one, two⟩, rfl⟩
  rw [← exactly]
  exact Finset.card_image_le

private theorem orPathDegree (C : Circuit) {w v : ℕ} (path : Relation.ReflTransGen (OrStep 26 C) w v) :
    (C.lineDegrees 26 (Finset.Ico 13 26)).getD v 0 ≤ (C.lineDegrees 26 (Finset.Ico 13 26)).getD w 0 := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head step _ ih =>
    obtain ⟨j, valid, rfl, _, member, earlier⟩ := step
    exact ih.trans (degreeOfOperand C 26 (Finset.Ico 13 26) valid earlier
      (by simpa only [gateAt_eq valid] using member))

theorem leafDegreeLeWireDegree (C : Circuit) (ao : IsAO2 26 C) (distinct : ∀ g ∈ C.gates, g.inputs.Nodup)
    {w : ℕ} (available : w < 26+C.gates.length) {u : Fin 26} (leaf : u ∈ support C w) :
    (C.lineDegrees 26 (Finset.Ico 13 26)).getD u.val 0 ≤ (C.lineDegrees 26 (Finset.Ico 13 26)).getD w 0 := by
  rw [supportEqualsOrIn C ao distinct w available] at leaf
  exact orPathDegree C (mem_orIn_reach u leaf)

theorem rawLineSupportDegreePositive (C : Circuit) {w : ℕ} (nonempty : (rawLineSupport C w).Nonempty) :
    1 ≤ (C.lineDegrees 26 (Finset.Ico 13 26)).getD w 0 := by
  obtain ⟨l, belongs⟩ := nonempty
  have degree := orPathDegree C (mem_orIn_reach (Fin.natAdd 13 l) (Finset.mem_filter.mp belongs).2)
  have before := (Fin.natAdd 13 l).isLt
  have marked : (Fin.natAdd 13 l).val ∈ Finset.Ico 13 26 := Finset.mem_Ico.mpr ⟨by simp, before⟩
  rw [degreeOfRawInput C 26 (Finset.Ico 13 26) before, ite_eq_left marked] at degree
  exact degree

theorem degreeOfAnd (C : Circuit) (ao : IsAO2 26 C) {j : ℕ}
    (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and) :
    (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 =
      (C.lineDegrees 26 (Finset.Ico 13 26)).getD (opnd C j 0) 0 +
      (C.lineDegrees 26 (Finset.Ico 13 26)).getD (opnd C j 1) 0 := by
  obtain ⟨l, r, operands⟩ := binaryInputs ao valid
  have degree := degreeWithEarlierOperands C 26 (Finset.Ico 13 26) valid (fun w mem =>
    ao.2.1 j valid w (by simpa only [gateAt_eq valid] using mem))
  rw [← gateAt_eq valid] at degree
  simp only [Gate.lineDegree, andOp, ite_true, operands, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero] at degree
  have left : opnd C j 0 = l := by simp [opnd, operands]
  have right : opnd C j 1 = r := by simp [opnd, operands]
  simpa only [left, right] using degree

theorem degreeTwoFromBothLineSupports (C : Circuit) (ao : IsAO2 26 C) {j : ℕ}
    (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    (bound : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 ≤ 2)
    (left : (rawLineSupport C (opnd C j 0)).Nonempty)
    (right : (rawLineSupport C (opnd C j 1)).Nonempty) :
    (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2 ∧
      ∀ b : Fin 2, (C.lineDegrees 26 (Finset.Ico 13 26)).getD (opnd C j b) 0 = 1 := by
  have leftDegree := rawLineSupportDegreePositive C left
  have rightDegree := rawLineSupportDegreePositive C right
  have degree := degreeOfAnd C ao valid andOp
  refine ⟨by omega, ?_⟩
  intro b
  fin_cases b
  · change (C.lineDegrees 26 (Finset.Ico 13 26)).getD (opnd C j 0) 0 = 1
    omega
  · change (C.lineDegrees 26 (Finset.Ico 13 26)).getD (opnd C j 1) 0 = 1
    omega

theorem rootDemand (C : Circuit) (computes : ComputesIncidence singerLines3 C) {u v : Fin 26}
    (edge : wireIncident u v) : demand C C.output u v := by
  obtain ⟨p, l, incident, orientation⟩ := edge
  refine ⟨p, l, incident, orientation, Relation.ReflTransGen.refl, ?_⟩
  change C.eval (incidenceInput {p} {l}) = true
  rw [computes]
  simp [incidenceFun, incident]

theorem demandAtInput (C : Circuit) {w : ℕ} (below : w < 26) {u v : Fin 26} (used : demand C w u v) :
    u ∈ support C w ∨ v ∈ support C w := by
  obtain ⟨p, l, _, orientation, _, active⟩ := used
  let z : Fin 26 := ⟨w, below⟩
  have bit : incidenceBits {p} {l} z = true := by
    change val C (incidenceInput {p} {l}) z.val = true at active
    rwa [← incidenceBits_eq, PEqualNP.Outside.L_meta_5869.val_ofFn] at active
  have endpoint : z = Fin.castAdd 13 p ∨ z = Fin.natAdd 13 l := by
    have every : ∀ z : Fin 26, incidenceBits {p} {l} z = true →
        z = Fin.castAdd 13 p ∨ z = Fin.natAdd 13 l := by
      intro i
      refine Fin.addCases (motive := fun w : Fin (13 + 13) => incidenceBits {p} {l} w = true →
        w = Fin.castAdd 13 p ∨ w = Fin.natAdd 13 l) ?_ ?_ i
      · intro q h
        have eq : q = p := by simpa [incidenceBits_point] using h
        exact Or.inl (by rw [eq])
      · intro m h
        change incidenceBits {p} {l} (Fin.natAdd 13 m) = true at h
        rw [incidenceBits_line] at h
        exact Or.inr (congrArg (Fin.natAdd 13) (by simpa using h))
    exact every z bit
  unfold support
  rw [leaves_input _ _ _ below]
  change u ∈ ({z} : Finset (Fin 26)) ∨ v ∈ ({z} : Finset (Fin 26))
  rcases orientation with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases endpoint with eq | eq <;> simp [eq]

theorem demandAtOr (C : Circuit) (ao : IsAO2 26 C) {j : ℕ} (valid : j < C.gates.length)
    (op : (gateAt C j).op = GateOp.or) {u v : Fin 26} (used : demand C (26+j) u v) :
    demand C (opnd C j 0) u v ∨ demand C (opnd C j 1) u v := by
  obtain ⟨p, l, incident, orientation, path, active⟩ := used
  obtain ⟨w, member, _, on⟩ := (val_or (by simp [incidenceInput]) valid op).mp active
  have extend : EnabledStep C {p} {l} (26+j) w := by
    refine ⟨j, valid, rfl, ?_, Or.inl ?_⟩
    · simpa only [gateAt_eq valid] using member
    · simpa only [gateAt_eq valid] using op
  have d : demand C w u v := ⟨p, l, incident, orientation, path.tail extend, on⟩
  obtain ⟨b, equal⟩ := inputsAsOpnd ao valid member
  fin_cases b
  · exact Or.inl (equal ▸ d)
  · exact Or.inr (equal ▸ d)

theorem demandAtAnd (C : Circuit) (ao : IsAO2 26 C) {j : ℕ} (valid : j < C.gates.length)
    (op : (gateAt C j).op = GateOp.and) {u v : Fin 26} (used : demand C (26+j) u v)
    (b : Fin 2) : demand C (opnd C j b) u v := by
  obtain ⟨p, l, incident, orientation, path, active⟩ := used
  have inputs := (val_and (by simp [incidenceInput]) valid op).mp active
  have member := opndMem ao valid b
  have extend : EnabledStep C {p} {l} (26+j) (opnd C j b) := by
    refine ⟨j, valid, rfl, by simpa only [gateAt_eq valid] using member, Or.inr ⟨?_, ?_⟩⟩
    · simpa only [gateAt_eq valid] using op
    · intro w belongs
      exact (inputs w (by simpa only [gateAt_eq valid] using belongs)).2
  exact ⟨p, l, incident, orientation, path.tail extend, (inputs _ member).2⟩

#print axioms supportEqualsOrIn

end PG3DemandModel

namespace PG3CommonInput

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_5869 (val val_ofFn reach_var_val mem_orIn_reach opndBound)
open PG3RawLineContext PG3DemandModel PG3SilentDegree PG3SilentGate PG3EssentialPair PG3EssentialOr

theorem copySharedInput (C : Circuit) (ao : IsAO2 26 C) (distinct : ∀ g ∈ C.gates, g.inputs.Nodup)
    (computes : ComputesIncidence singerLines3 C) {j : ℕ} (valid : j < C.gates.length)
    (andOp : (gateAt C j).op = GateOp.and) (u : Fin 26)
    (common : ∀ b : Fin 2, u ∈ support C (opnd C j b))
    (needed : ∀ p l : Fin 13, p ∈ singerLines3 l → offValue C (26+j) {p} {l} = false →
      u = Fin.castAdd 13 p ∨ u = Fin.natAdd 13 l) :
    ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) = (replaceGate C j (copyWire u.val)).eval (incidenceInput X Y) := by
  have mono : Monotone2 C := fun g hg => ⟨ao.1 g hg, (ao.2.2 g hg).le⟩
  have earlier : u.val < 26+j := by have := u.isLt; omega
  refine copyPreservesIfDominated C mono computes valid earlier ?_ ?_
  · intro X Y on
    apply (signalOperands C ao valid andOp X Y).mpr
    intro b
    have before := opndBound ao valid b
    have raw := supportEqualsOrIn C ao distinct (opnd C j b) (by omega) ▸ common b
    change val C (incidenceInput X Y) u.val = true at on
    rw [← incidenceBits_eq, val_ofFn] at on
    rw [← incidenceBits_eq]
    exact reach_var_val (incidenceBits X Y) _ u (mem_orIn_reach u raw) on
  · intro p l inc off
    rcases needed p l inc off with rfl | rfl
    · change val C (incidenceInput {p} {l}) (Fin.castAdd 13 p).val = true
      rw [← incidenceBits_eq, val_ofFn, incidenceBits_point]
      simp
    · change val C (incidenceInput {p} {l}) (Fin.natAdd 13 l).val = true
      rw [← incidenceBits_eq, val_ofFn, incidenceBits_line]
      simp

theorem copySingleSharedInputWithoutCrossings (C : Circuit) (ao : IsAO2 26 C) (distinct : ∀ g ∈ C.gates, g.inputs.Nodup)
    (computes : ComputesIncidence singerLines3 C) {j : ℕ} (valid : j < C.gates.length)
    (andOp : (gateAt C j).op = GateOp.and) (essential : ∃ p l : Fin 13, p ∈ singerLines3 l ∧ offValue C (26+j) {p} {l} = false)
    (few : (support C (opnd C j 0) ∩ support C (opnd C j 1)).card ≤ 1)
    (noCross : ∀ p l : Fin 13, p ∈ singerLines3 l →
      ¬ (Fin.castAdd 13 p ∈ support C (opnd C j 0) ∧ Fin.natAdd 13 l ∈ support C (opnd C j 1)) ∧
      ¬ (Fin.castAdd 13 p ∈ support C (opnd C j 1) ∧ Fin.natAdd 13 l ∈ support C (opnd C j 0)))
    (rawEnough : ∀ (b : Fin 2) (p l : Fin 13), p ∈ singerLines3 l → offValue C (26+j) {p} {l} = false →
      val C (incidenceInput {p} {l}) (opnd C j b) = true →
      Fin.castAdd 13 p ∈ support C (opnd C j b) ∨ Fin.natAdd 13 l ∈ support C (opnd C j b)) :
    ∃ u : Fin 26, (∀ b : Fin 2, u ∈ support C (opnd C j b)) ∧
      ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) = (replaceGate C j (copyWire u.val)).eval (incidenceInput X Y) := by
  have witness (p l : Fin 13) (inc : p ∈ singerLines3 l) (off : offValue C (26+j) {p} {l} = false) :
      ∃ u : Fin 26, u ∈ support C (opnd C j 0) ∩ support C (opnd C j 1) ∧
        (u = Fin.castAdd 13 p ∨ u = Fin.natAdd 13 l) := by
    have on := (signalOperands C ao valid andOp {p} {l}).mp (essentialSignalTrue C computes j p l inc off)
    rcases rawEnough 0 p l inc off (on 0) with left | left <;> rcases rawEnough 1 p l inc off (on 1) with right | right
    · exact ⟨_, Finset.mem_inter.mpr ⟨left, right⟩, Or.inl rfl⟩
    · exact ((noCross p l inc).1 ⟨left, right⟩).elim
    · exact ((noCross p l inc).2 ⟨right, left⟩).elim
    · exact ⟨_, Finset.mem_inter.mpr ⟨left, right⟩, Or.inr rfl⟩
  obtain ⟨p, l, inc, off⟩ := essential
  obtain ⟨u, member, _⟩ := witness p l inc off
  have common : ∀ b : Fin 2, u ∈ support C (opnd C j b) := by
    intro b
    have two := Finset.mem_inter.mp member
    fin_cases b
    · exact two.1
    · exact two.2
  refine ⟨u, common, copySharedInput C ao distinct computes valid andOp u common ?_⟩
  intro q m incQ offQ
  obtain ⟨v, memV, on⟩ := witness q m incQ offQ
  have same := Finset.card_le_one.mp few v memV u member
  exact same ▸ on

theorem anOperandNeedsMoreThanRawLeaves (C : Circuit) (ao : IsAO2 26 C)
    (distinct : ∀ g ∈ C.gates, g.inputs.Nodup) (computes : ComputesIncidence singerLines3 C)
    {j : ℕ} (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    (essential : ∃ p l : Fin 13, p ∈ singerLines3 l ∧ offValue C (26+j) {p} {l} = false)
    (few : (support C (opnd C j 0) ∩ support C (opnd C j 1)).card ≤ 1)
    (noCross : ∀ p l : Fin 13, p ∈ singerLines3 l →
      ¬ (Fin.castAdd 13 p ∈ support C (opnd C j 0) ∧ Fin.natAdd 13 l ∈ support C (opnd C j 1)) ∧
      ¬ (Fin.castAdd 13 p ∈ support C (opnd C j 1) ∧ Fin.natAdd 13 l ∈ support C (opnd C j 0)))
    (noCopy : ∀ w < 26+j, (C.lineDegrees 26 (Finset.Ico 13 26)).getD w 0 ≤
      (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 →
      ¬ ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) = (replaceGate C j (copyWire w)).eval (incidenceInput X Y)) :
    ∃ (b : Fin 2) (p l : Fin 13), p ∈ singerLines3 l ∧ offValue C (26+j) {p} {l} = false ∧
      val C (incidenceInput {p} {l}) (opnd C j b) = true ∧
      Fin.castAdd 13 p ∉ support C (opnd C j b) ∧ Fin.natAdd 13 l ∉ support C (opnd C j b) := by
  by_contra absent
  have rawEnough (b : Fin 2) (p l : Fin 13) (inc : p ∈ singerLines3 l)
      (off : offValue C (26+j) {p} {l} = false) (on : val C (incidenceInput {p} {l}) (opnd C j b) = true) :
      Fin.castAdd 13 p ∈ support C (opnd C j b) ∨ Fin.natAdd 13 l ∈ support C (opnd C j b) := by
    by_contra neither
    exact absent ⟨b, p, l, inc, off, on, not_or.mp neither⟩
  obtain ⟨u, common, same⟩ := copySingleSharedInputWithoutCrossings C ao distinct computes valid andOp essential few noCross rawEnough
  have earlier := opndBound ao valid 0
  have degree := leafDegreeLeWireDegree C ao distinct (by omega : opnd C j 0 < 26+C.gates.length) (common 0)
  have sum := degreeOfAnd C ao valid andOp
  have ordered : (C.lineDegrees 26 (Finset.Ico 13 26)).getD u.val 0 ≤
      (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 := by omega
  exact noCopy u.val (by have := u.isLt; omega) ordered same

#print axioms copySharedInput
#print axioms copySingleSharedInputWithoutCrossings
#print axioms anOperandNeedsMoreThanRawLeaves

end PG3CommonInput

namespace PG3SingletonSupports

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_5869 (gateAt_eq gateAt_mem opndBound opndMem val val_ofFn val_or val_and)
open PEqualNP.Outside.L_meta_19026_clean
open PG3SilentDegree PG3DemandModel PG3RawLineContext

def leavesWithSingletons (C : Circuit) (ao : IsAO2 26 C) (keep : ℕ → Finset (Fin 26)) (w : ℕ) : Finset (Fin 26) :=
  if input : w < 26 then {⟨w, input⟩}
  else
    let j := w-26
    if gate : j < C.gates.length then
      if modelAnd 26 C.gates (w+1) then keep j
      else leavesWithSingletons C ao keep (opnd C j 0) ∪ leavesWithSingletons C ao keep (opnd C j 1)
    else ∅
termination_by w
decreasing_by
  · have h : opnd C (w-26) 0 < 26+(w-26) := opndBound ao gate 0
    omega
  · have h : opnd C (w-26) 1 < 26+(w-26) := opndBound ao gate 1
    omega

theorem supportAtInput (C : Circuit) (ao : IsAO2 26 C) (keep : ℕ → Finset (Fin 26)) {w : ℕ} (below : w < 26) :
    leavesWithSingletons C ao keep w = {⟨w, below⟩} := by
  rw [leavesWithSingletons]
  simp [below]

theorem supportAtGate (C : Circuit) (ao : IsAO2 26 C) (keep : ℕ → Finset (Fin 26))
    {j : ℕ} (valid : j < C.gates.length) : leavesWithSingletons C ao keep (26+j) =
      if modelAnd 26 C.gates (27+j) then keep j else
        leavesWithSingletons C ao keep (opnd C j 0) ∪ leavesWithSingletons C ao keep (opnd C j 1) := by
  rw [leavesWithSingletons]
  simp only [show ¬ 26+j < 26 by omega, dite_false, Nat.add_sub_cancel_left,
    dite_eq_left valid, show 26+j+1 = 27+j by omega]

theorem keepsSingletonTruth (C : Circuit) (ao : IsAO2 26 C) (distinct : ∀ g ∈ C.gates, g.inputs.Nodup)
    (keep : ℕ → Finset (Fin 26))
    (safe : ∀ j < C.gates.length, (gateAt C j).op = GateOp.and → ∀ u ∈ keep j,
      val C (List.ofFn (singletonBits u)) (26+j) = true) :
    ∀ w < 26+C.gates.length, ∀ u ∈ leavesWithSingletons C ao keep w,
      val C (List.ofFn (singletonBits u)) w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro available u member
    by_cases input : w < 26
    · rw [supportAtInput C ao keep input, Finset.mem_singleton] at member
      subst u
      let x : Fin 26 := ⟨w, input⟩
      change val C (List.ofFn (singletonBits x)) x.val = true
      rw [val_ofFn]
      simp [singletonBits]
    · obtain ⟨j, rfl⟩ : ∃ j, w = 26+j := ⟨w-26, by omega⟩
      have valid : j < C.gates.length := by omega
      have kind := modelAndIff C ao distinct valid
      rw [supportAtGate C ao keep valid] at member
      rcases ao.1 _ (gateAt_mem valid) with andOp | orOp
      · rw [ite_eq_left (kind.mpr andOp)] at member
        exact safe j valid andOp u member
      · have notAnd : ¬ modelAnd 26 C.gates (27+j) = true := fun h => by
          have op := kind.mp h
          rw [orOp] at op
          cases op
        simp only [ite_eq_right notAnd, Finset.mem_union] at member
        have use (b : Fin 2) (m : u ∈ leavesWithSingletons C ao keep (opnd C j b)) :
            val C (List.ofFn (singletonBits u)) (26+j) = true := by
          have earlier := opndBound ao valid b
          exact (val_or (by simp) valid orOp).mpr ⟨_, opndMem ao valid b, earlier,
            ih _ earlier (earlier.trans available) u m⟩
        exact member.elim (use 0) (use 1)

theorem sameThroughDegreeOne (C : Circuit) (ao : IsAO2 26 C)
    (keep : ℕ → Finset (Fin 26))
    (onlyTwo : ∀ j < C.gates.length, (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 ≤ 1 → keep j = ∅) :
    ∀ w < 26+C.gates.length, (C.lineDegrees 26 (Finset.Ico 13 26)).getD w 0 ≤ 1 →
      leavesWithSingletons C ao keep w = support C w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro available small
    by_cases input : w < 26
    · rw [supportAtInput C ao keep input, support, leaves_input _ _ _ input]
    · obtain ⟨j, rfl⟩ : ∃ j, w = 26+j := ⟨w-26, by omega⟩
      have valid : j < C.gates.length := by omega
      rw [supportAtGate C ao keep valid, supportOfGate C ao valid]
      split
      · exact onlyTwo j valid small
      · have unchanged (b : Fin 2) : leavesWithSingletons C ao keep (opnd C j b) = support C (opnd C j b) := by
          have earlier := opndBound ao valid b
          have degree := degreeOfOperand C 26 (Finset.Ico 13 26) valid earlier
            (by simpa only [gateAt_eq valid] using opndMem ao valid b)
          exact ih _ earlier (earlier.trans available) (degree.trans small)
        rw [unchanged 0, unchanged 1]

theorem pairCleanOnEnlargedLeaves (C : Circuit) (ao : IsAO2 26 C)
    (keep : ℕ → Finset (Fin 26)) {j : ℕ} (valid : j < C.gates.length) (op : (gateAt C j).op = GateOp.and)
    (sound : ∀ w < 26+C.gates.length, ∀ u ∈ leavesWithSingletons C ao keep w,
      val C (List.ofFn (singletonBits u)) w = true)
    (clean : ∀ u v : Fin 26, val C (List.ofFn (pairBits u v)) (26+j) = true → wireIncident u v)
    (u : Fin 26) (left : u ∈ leavesWithSingletons C ao keep (opnd C j 0))
    (v : Fin 26) (right : v ∈ leavesWithSingletons C ao keep (opnd C j 1)) : wireIncident u v := by
  have mono : Monotone2 C := fun g hg => ⟨ao.1 g hg, (ao.2.2 g hg).le⟩
  have a := opndBound ao valid 0
  have b := opndBound ao valid 1
  have onA := sound _ (by omega : opnd C j 0 < 26+C.gates.length) u left
  have onB := sound _ (by omega : opnd C j 1 < 26+C.gates.length) v right
  have extendA : ∀ z, singletonBits u z = true → pairBits u v z = true := by
    intro z on
    simp only [singletonBits, decide_eq_true_eq] at on
    simp [pairBits, on]
  have extendB : ∀ z, singletonBits v z = true → pairBits u v z = true := by
    intro z on
    simp only [singletonBits, decide_eq_true_eq] at on
    simp [pairBits, on]
  apply clean u v
  have both := PEqualNP.Outside.L_meta_5869.andValOperands ao valid op (pairBits u v)
  rw [PEqualNP.Outside.L_meta_5869.gateVal_eq_val] at both
  apply both.mpr
  intro side
  fin_cases side
  · exact PEqualNP.Outside.L_meta_19006.Helpers.wires_mono C mono _ _ extendA _ onA
  · exact PEqualNP.Outside.L_meta_19006.Helpers.wires_mono C mono _ _ extendB _ onB

private theorem pointOrLine : ∀ u : Fin 26, (∃ p : Fin 13, u = Fin.castAdd 13 p) ∨
    (∃ l : Fin 13, u = Fin.natAdd 13 l) := by decide +kernel

theorem zeroDegreeLeavesArePoints (C : Circuit) (ao : IsAO2 26 C) (distinct : ∀ g ∈ C.gates, g.inputs.Nodup)
    (keep : ℕ → Finset (Fin 26))
    (onlyTwo : ∀ j < C.gates.length, (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 ≤ 1 → keep j = ∅)
    {w : ℕ} (available : w < 26+C.gates.length) (zero : (C.lineDegrees 26 (Finset.Ico 13 26)).getD w 0 = 0) :
    ∀ u ∈ leavesWithSingletons C ao keep w, ∃ p : Fin 13, u = Fin.castAdd 13 p := by
  intro u mem
  rcases pointOrLine u with point | ⟨l, rfl⟩
  · exact point
  · rw [sameThroughDegreeOne C ao keep onlyTwo w available (by rw [zero]; decide), supportEqualsOrIn C ao distinct w available] at mem
    have raw : l ∈ rawLineSupport C w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem⟩
    have positive := rawLineSupportDegreePositive C ⟨l, raw⟩
    omega

theorem leavesAreLinesWhenFalseOnPoints (C : Circuit) (mono : Monotone2 C) (S : ℕ → Finset (Fin 26))
    (sound : ∀ w < 26+C.gates.length, ∀ u ∈ S w, val C (List.ofFn (singletonBits u)) w = true)
    {w : ℕ} (available : w < 26+C.gates.length) (off : wireValue C w Finset.univ ∅ = false) :
    ∀ u ∈ S w, ∃ l : Fin 13, u = Fin.natAdd 13 l := by
  intro u leaf
  rcases pointOrLine u with ⟨p, rfl⟩ | line
  · have on := sound w available (Fin.castAdd 13 p) leaf
    have grow : ∀ z, singletonBits (Fin.castAdd 13 p) z = true → (incidenceBits Finset.univ ∅) z = true := by
      intro z h
      have eq : z = Fin.castAdd 13 p := by simpa [singletonBits] using h
      subst z
      simp [incidenceBits_point]
    have accepted := PEqualNP.Outside.L_meta_19006.Helpers.wires_mono C mono _ _ grow w on
    rw [incidenceBits_eq] at accepted
    exact (Bool.false_ne_true (off.symm.trans accepted)).elim
  · exact line

#print axioms keepsSingletonTruth
#print axioms sameThroughDegreeOne
#print axioms pairCleanOnEnlargedLeaves
#print axioms zeroDegreeLeavesArePoints
#print axioms leavesAreLinesWhenFalseOnPoints

end PG3SingletonSupports

namespace PG3StarEdges

open PEqualNP.Outside.L_meta_19026_clean

theorem edgeHalfFromStars (n k N : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : ℕ → Finset (Fin n)) (a b : ℕ → ℕ) (A coverOnly : ℕ → Bool)
    (cOf : ℕ → Fin n) (jOf : ℕ → ℕ)
    (hc4 : ∀ a b c d : Fin n, a ≠ c → b ≠ d →
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hsmall : ∀ w < k, (S w).card ≤ 1)
    (hparents : ∀ w, k ≤ w → w < N → a w < w ∧ b w < w)
    (andSmall : ∀ w, k ≤ w → w < N → A w = true → (S w).card ≤ 1)
    (hunion : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (hcover : ∀ u v, G.Adj u v → ∃ w, k ≤ w ∧ w < N ∧ A w = true ∧ coverOnly w = false ∧
      jOf w < N ∧ (∀ x ∈ S (jOf w), G.Adj (cOf w) x) ∧
      ((u = cOf w ∧ v ∈ S (jOf w)) ∨ (v = cOf w ∧ u ∈ S (jOf w)))) :
    G.edgeFinset.card ≤
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = true ∧ coverOnly w = false)).card +
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ 1 < (S w).card)).card := by
  classical
  cases isEmpty_or_nonempty (Fin n) with
  | inl h =>
    have := h
    have he : G.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem (fun e => isEmptyElim e)
    simp [he]
  | inr hn =>
    let z := Classical.choice hn
    let AS := (Finset.range N).filter (fun w => k ≤ w ∧ A w = true ∧ coverOnly w = false)
    let OS := (Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ 1 < (S w).card)
    let adj (c : Fin n) (w : ℕ) := ∀ x ∈ S w, G.Adj c x
    let F (c : Fin n) (w : ℕ) := if w < N ∧ adj c w then S w else ∅
    let oc (w : ℕ) := if h : ∃ c, adj c w then h.choose else z
    have owner_eq (w : ℕ) (c : Fin n) (hbig : 1 < (S w).card) (h : adj c w) : oc w = c := by
      have hex : ∃ c, adj c w := ⟨c,h⟩
      have h' : adj (oc w) w := by simpa [oc, hex] using hex.choose_spec
      by_contra hne
      obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hbig
      exact hc4 (oc w) u c v hne huv ⟨h' u hu, (h u hu).symm, h v hv, (h' v hv).symm⟩
    let R (c : Fin n) := (AS.filter (fun w => cOf w = c)).image jOf
    let B (c : Fin n) := OS.filter (fun w => oc w = c)
    have hlocal (c : Fin n) : ((R c).biUnion (F c)).card ≤ (R c).card + (B c).card := by
      apply dag_union_bound
      intro i hi
      by_cases hgood : i < N ∧ adj c i
      · have hf : F c i = S i := ite_eq_left hgood
        rw [hf] at hi
        have hk : k ≤ i := by by_contra! h; have := hsmall i h; omega
        have hA : A i = false := by
          cases he : A i with
          | false => rfl
          | true => exact (Nat.not_lt_of_ge (andSmall i hk hgood.1 he) hi).elim
        have ⟨ha,hb⟩ := hparents i hk hgood.1
        have hu := hunion i hk hgood.1 hA
        have hfa : F c (a i) = S (a i) := ite_eq_left ⟨by omega,
          fun x hx => hgood.2 x (hu ▸ Finset.mem_union_left _ hx)⟩
        have hfb : F c (b i) = S (b i) := ite_eq_left ⟨by omega,
          fun x hx => hgood.2 x (hu ▸ Finset.mem_union_right _ hx)⟩
        right
        refine ⟨?_, a i, ha, b i, hb, ?_⟩
        · simp [B, OS, hgood.1, hk, hA, hi, owner_eq i c hi hgood.2]
        · rw [hf,hfa,hfb,hu]
      · simp [F,hgood] at hi
    let E (c : Fin n) := ((R c).biUnion (F c)).image (fun x => s(c,x))
    have subset : G.edgeFinset ⊆ Finset.univ.biUnion E := by
      intro e
      induction e using Sym2.inductionOn with
      | _ u v =>
        intro he
        have huv : G.Adj u v := G.mem_edgeFinset.mp he
        obtain ⟨w,hk,hN,hA,hex,available,adjacent,how⟩ := hcover u v huv
        have hw : w ∈ AS := by simp [AS,hN,hk,hA,hex]
        have hj : jOf w ∈ R (cOf w) := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw,rfl⟩)
        have member (t : Fin n) (ht : t ∈ F (cOf w) (jOf w)) :
            s(cOf w,t) ∈ Finset.univ.biUnion E :=
          Finset.mem_biUnion.mpr ⟨cOf w, Finset.mem_univ _,
            Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨jOf w,hj,ht⟩)⟩
        have chosen : F (cOf w) (jOf w) = S (jOf w) := ite_eq_left ⟨available, adjacent⟩
        rcases how with ⟨eq, hv⟩ | ⟨eq, hu⟩
        · simpa only [← eq] using member v (chosen.symm ▸ hv)
        · simpa only [← eq, Sym2.eq_swap] using member u (chosen.symm ▸ hu)
    have hrs : (∑ c, (AS.filter (fun w => cOf w = c)).card) = AS.card :=
      (Finset.card_eq_sum_card_fiberwise (f := cOf) (t := Finset.univ) (by simp)).symm
    have hbs : (∑ c, (B c).card) = OS.card :=
      (Finset.card_eq_sum_card_fiberwise (f := oc) (t := Finset.univ) (by simp)).symm
    calc
      G.edgeFinset.card ≤ (Finset.univ.biUnion E).card := Finset.card_le_card subset
      _ ≤ ∑ c, (E c).card := Finset.card_biUnion_le
      _ ≤ ∑ c, ((AS.filter (fun w => cOf w = c)).card + (B c).card) := by
        apply Finset.sum_le_sum
        intro c _
        exact Finset.card_image_le.trans ((hlocal c).trans (Nat.add_le_add_right Finset.card_image_le _))
      _ = _ := by rw [Finset.sum_add_distrib, hrs, hbs]

#print axioms edgeHalfFromStars

end PG3StarEdges

namespace PG3CountStars

open PEqualNP.Outside.L_meta_19026_clean PG3CoverExceptions PG3StarEdges

theorem countWithAssignedStars (n k N r L : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S extra : ℕ → Finset (Fin n)) (H : ℕ → Fin n → Fin n → Prop) (a b : ℕ → ℕ)
    (A exceptional coverOnly : ℕ → Bool) (cOf : ℕ → Fin n) (jOf : ℕ → ℕ)
    (noRectangle : ∀ x y z t : Fin n, x ≠ z → y ≠ t → ¬ (G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x))
    (hr : r < N) (rootEmpty : S r = ∅) (rootDemand : ∀ u v, G.Adj u v → H r u v)
    (smallInputs : ∀ w < k, (S w).card ≤ 1)
    (inputHit : ∀ w u v, w < k → H w u v → u ∈ S w ∨ v ∈ S w)
    (ha : ∀ w, k ≤ w → w < N → a w < w) (hb : ∀ w, k ≤ w → w < N → b w < w)
    (orSupport : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (orHit : ∀ w u v, k ≤ w → w < N → A w = false → H w u v → H (a w) u v ∨ H (b w) u v)
    (andHit : ∀ w u v, k ≤ w → w < N → A w = true → H w u v → H (a w) u v ∧ H (b w) u v)
    (andSmall : ∀ w, k ≤ w → w < N → A w = true → (S w).card ≤ 1)
    (singleSide : ∀ w, k ≤ w → w < N → A w = true → exceptional w = false →
      (S (a w)).card ≤ 1 ∨ (S (b w)).card ≤ 1)
    (noDoubleCharge : ∀ w, k ≤ w → w < N → A w = true → coverOnly w = false → exceptional w = true →
      (extra w).card ≤ 1)
    (starCover : ∀ u v, G.Adj u v → ∃ w, k ≤ w ∧ w < N ∧ A w = true ∧ coverOnly w = false ∧
      jOf w < N ∧ (∀ x ∈ S (jOf w), G.Adj (cOf w) x) ∧
      ((u = cOf w ∧ v ∈ S (jOf w)) ∨ (v = cOf w ∧ u ∈ S (jOf w))))
    (extraHits : ∀ w u v, k ≤ w → w < N → A w = true → exceptional w = true →
      1 < (S (a w)).card → 1 < (S (b w)).card → H w u v →
      u ∈ extra w ∨ v ∈ extra w)
    (extraSize : ∀ w, k ≤ w → w < N → A w = true → exceptional w = true →
      1 < (S (a w)).card → 1 < (S (b w)).card → (extra w).card ≤ 2)
    (inputWire : Fin n → ℕ) (inputW : ∀ v, inputWire v < k) (inputS : ∀ v, S (inputWire v) = {v})
    (total : ((Finset.range N).filter (fun w => k ≤ w)).card ≤ L) :
    ∃ T : Finset (Fin n), (∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T) ∧ G.edgeFinset.card + T.card ≤ L+1 := by
  classical
  have edges := edgeHalfFromStars n k N G S a b A coverOnly cOf jOf noRectangle smallInputs
    (fun w lo hi => ⟨ha w lo hi, hb w lo hi⟩) andSmall orSupport starCover
  obtain ⟨T, cover, bound⟩ := coverHalfWithExceptions n k N r G S extra H a b A exceptional hr rootEmpty rootDemand
    inputHit ha hb orSupport orHit andHit singleSide extraHits extraSize inputWire inputW inputS
  let E := (Finset.range N).filter (fun w => k ≤ w ∧ A w = true ∧ coverOnly w = false)
  let O := (Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ 1 < (S w).card)
  let B := (Finset.range N).filter (fun w => k ≤ w ∧
    ((A w = false ∧ (S w).card ≤ 1) ∨ (A w = true ∧ exceptional w = true ∧ 1 < (extra w).card)))
  have separate : Disjoint E O := Finset.disjoint_left.mpr (by
    intro w e o
    have eData := (Finset.mem_filter.mp e).2
    have oData := (Finset.mem_filter.mp o).2
    exact Bool.false_ne_true (oData.2.1.symm.trans eData.2.1))
  have separateB : Disjoint (E ∪ O) B := Finset.disjoint_left.mpr (by
    intro w eo bmem
    rcases Finset.mem_union.mp eo with e | o
    · have eData := (Finset.mem_filter.mp e).2
      rcases (Finset.mem_filter.mp bmem).2.2 with bData | bData
      · exact Bool.false_ne_true (bData.1.symm.trans eData.2.1)
      · exact (Nat.not_lt_of_ge (noDoubleCharge w eData.1 (Finset.mem_range.mp (Finset.mem_filter.mp e).1) eData.2.1 eData.2.2 bData.2.1)) bData.2.2
    · have oData := (Finset.mem_filter.mp o).2
      rcases (Finset.mem_filter.mp bmem).2.2 with bData | bData
      · exact (Nat.not_lt_of_ge bData.2) oData.2.2
      · exact Bool.false_ne_true (oData.2.1.symm.trans bData.1))
  have inside : (E ∪ O) ∪ B ⊆ (Finset.range N).filter (fun w => k ≤ w) := by
    intro w h
    rcases Finset.mem_union.mp h with eo | bm
    · rcases Finset.mem_union.mp eo with e | o
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp e).1, (Finset.mem_filter.mp e).2.1⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp o).1, (Finset.mem_filter.mp o).2.1⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp bm).1, (Finset.mem_filter.mp bm).2.1⟩
  have count := (Finset.card_le_card inside).trans total
  rw [Finset.card_union_of_disjoint separateB, Finset.card_union_of_disjoint separate] at count
  change G.edgeFinset.card ≤ E.card+O.card at edges
  change T.card ≤ 1+B.card at bound
  exact ⟨T, cover, by omega⟩

#print axioms countWithAssignedStars

end PG3CountStars

namespace PG3StarWitness

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_5869 (opndBound val)
open PEqualNP.Outside.L_meta_19026_clean PEqualNP.Outside.L_meta_19026_context
open PG3RawLineContext PG3EnabledPath PG3DemandModel

def starOnLeaves (leaves : Finset (Fin 26)) (center u v : Fin 26) : Prop :=
  (∀ x ∈ leaves, planeGraph.Adj center x) ∧
    ((u = center ∧ v ∈ leaves) ∨ (v = center ∧ u ∈ leaves))

def starContains (C : Circuit) (center : Fin 26) (source : ℕ) (u v : Fin 26) : Prop :=
  starOnLeaves (support C source) center u v

theorem cleanStarOnSupports (side : Fin 2 → Finset (Fin 26))
    (clean : ∀ u ∈ side 0, ∀ v ∈ side 1, wireIncident u v) :
    ∃ c : Fin 26, ∃ b : Fin 2, ∀ u v,
      (u ∈ side 0 ∨ v ∈ side 0) → (u ∈ side 1 ∨ v ∈ side 1) → starOnLeaves (side b) c u v := by
  let L := side 0
  let R := side 1
  have join (u : Fin 26) (hu : u ∈ L) (v : Fin 26) (hv : v ∈ R) : planeGraph.Adj u v :=
    (planeGraphIncidence u v).mpr (clean u hu v hv)
  have separated (u : Fin 26) (left : u ∈ L) (right : u ∈ R) : False := planeGraph.loopless.irrefl u (join u left u right)
  have small : L.card ≤ 1 ∨ R.card ≤ 1 := by
    by_contra! large
    obtain ⟨u, hu, v, hv, ne⟩ := Finset.one_lt_card.mp large.1
    obtain ⟨p, hp, q, hq, diff⟩ := Finset.one_lt_card.mp large.2
    exact planeGraphNoRectangle u p v q ne diff ⟨join u hu p hp, (join v hv p hp).symm,
      join v hv q hq, (join u hu q hq).symm⟩
  rcases small with smallL | smallR
  · by_cases some : L.Nonempty
    · obtain ⟨c, hc⟩ := some
      refine ⟨c, 1, fun u v left right => ⟨fun x mem => join c hc x mem, ?_⟩⟩
      rcases left with ul | vl <;> rcases right with ur | vr
      · exact (separated u ul ur).elim
      · exact Or.inl ⟨Finset.card_le_one.mp smallL u ul c hc, vr⟩
      · exact Or.inr ⟨Finset.card_le_one.mp smallL v vl c hc, ur⟩
      · exact (separated v vl vr).elim
    · exact ⟨0, 0, fun u v left _ => (some (left.elim (fun h => ⟨u, h⟩) (fun h => ⟨v, h⟩))).elim⟩
  · by_cases some : R.Nonempty
    · obtain ⟨c, hc⟩ := some
      refine ⟨c, 0, fun u v left right => ⟨fun x mem => (join x mem c hc).symm, ?_⟩⟩
      rcases left with ul | vl <;> rcases right with ur | vr
      · exact (separated u ul ur).elim
      · exact Or.inr ⟨Finset.card_le_one.mp smallR v vr c hc, ul⟩
      · exact Or.inl ⟨Finset.card_le_one.mp smallR u ur c hc, vl⟩
      · exact (separated v vl vr).elim
    · exact ⟨0, 0, fun u v _ right => (some (right.elim (fun h => ⟨u, h⟩) (fun h => ⟨v, h⟩))).elim⟩

theorem cleanStarWitness (C : Circuit) (j : ℕ)
    (clean : ∀ u ∈ support C (opnd C j 0), ∀ v ∈ support C (opnd C j 1), wireIncident u v) :
    ∃ c : Fin 26, ∃ b : Fin 2, ∀ u v,
      (u ∈ support C (opnd C j 0) ∨ v ∈ support C (opnd C j 0)) →
      (u ∈ support C (opnd C j 1) ∨ v ∈ support C (opnd C j 1)) →
      starContains C c (opnd C j b) u v :=
  cleanStarOnSupports (fun b => support C (opnd C j b)) clean

theorem sharedLineStarWitness (C : Circuit) (ao : IsAO2 26 C) (distinct : ∀ g ∈ C.gates, g.inputs.Nodup)
    (computes : ComputesIncidence singerLines3 C) {j : ℕ} (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    (degree : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2)
    (pure : ∀ b : Fin 2, ∀ u ∈ support C (opnd C j b), ∃ l : Fin 13, u = Fin.natAdd 13 l)
    (context : PlaneSet → Bool)
    (override : ∀ X Y : PlaneSet, ∀ z : Bool,
      (overrideWires (26+j) z (incidenceInput X Y) C.gates).getD C.output false =
        (offValue C (26+j) X Y || (z && context X)))
    (onePoint : (Finset.univ.filter (fun p : Fin 13 => context {p} = true)).card ≤ 1) :
    ∃ c : Fin 26, ∃ b : Fin 2, ∀ u v, demand C (26+j) u v →
      (u ∈ support C (opnd C j 0) ∨ v ∈ support C (opnd C j 0)) →
      (u ∈ support C (opnd C j 1) ∨ v ∈ support C (opnd C j 1)) →
      starContains C c (opnd C j b) u v := by
  by_cases activated : ∃ p : Fin 13, context {p} = true
  · obtain ⟨p, active⟩ := activated
    have original (X Y : PlaneSet) : C.eval (incidenceInput X Y) =
        (offValue C (26+j) X Y || (wireValue C (26+j) X Y && context X)) := by
      have h := override X Y (wireValue C (26+j) X Y)
      unfold PG3RawLineContext.wireValue at h
      rwa [overrideWithOriginalValue] at h
    have pick : ∃ b : Fin 2, ∀ l ∈ rawLineSupport C (opnd C j b), p ∈ singerLines3 l := by
      rcases twoLineFactors C ao computes valid andOp original {p} active with left | right
      · exact ⟨0, by simpa [hitsLine] using left⟩
      · exact ⟨1, by simpa [hitsLine] using right⟩
    obtain ⟨b, chosen⟩ := pick
    have allAdj (x : Fin 26) (mem : x ∈ support C (opnd C j b)) : planeGraph.Adj (Fin.castAdd 13 p) x := by
      obtain ⟨l, rfl⟩ := pure b x mem
      have earlier := opndBound ao valid b
      rw [supportEqualsOrIn C ao distinct _ (by omega)] at mem
      have inc := chosen l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem⟩)
      exact (planeGraphIncidence _ _).mpr ⟨p, l, inc, Or.inl ⟨rfl, rfl⟩⟩
    have noPoint (q : Fin 13) (side : Fin 2) : Fin.castAdd 13 q ∉ support C (opnd C j side) := by
      intro mem
      obtain ⟨l, eq⟩ := pure side _ mem
      have values := congrArg Fin.val eq
      simp at values
      have := q.isLt
      omega
    refine ⟨Fin.castAdd 13 p, b, fun u v used left right => ⟨allAdj, ?_⟩⟩
    obtain ⟨q, l, _, orientation, path, _⟩ := used
    have activeQ := enabledDegreeTwoContext C ao computes valid degree bound context override {q} {l} path
    have memActive (s : Fin 13) (on : context {s} = true) :
        s ∈ (Finset.univ.filter (fun t : Fin 13 => context {t} = true)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, on⟩
    have same := Finset.card_le_one.mp onePoint q (memActive q activeQ) p (memActive p active)
    subst q
    have touched : u ∈ support C (opnd C j b) ∨ v ∈ support C (opnd C j b) := by
      fin_cases b <;> first | exact left | exact right
    rcases orientation with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, touched.resolve_left (noPoint p b)⟩
    · exact Or.inr ⟨rfl, touched.resolve_right (noPoint p b)⟩
  · refine ⟨0, 0, fun u v used _ _ => ?_⟩
    obtain ⟨q, l, _, _, path, _⟩ := used
    exact (activated ⟨q, enabledDegreeTwoContext C ao computes valid degree bound context override {q} {l} path⟩).elim

private theorem pairIncidence : ∀ p l : Fin 13,
    List.ofFn (pairBits (Fin.castAdd 13 p) (Fin.natAdd 13 l)) = incidenceInput {p} {l} := by decide +kernel

theorem singlePointOperandStar (C : Circuit) (ao : IsAO2 26 C) (computes : ComputesIncidence singerLines3 C)
    (S : ℕ → Finset (Fin 26)) {j : ℕ} (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
    (degree : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2) (side : Fin 2) (p : Fin 13)
    (guard : S (opnd C j side) = {Fin.castAdd 13 p})
    (lines : ∀ u ∈ S (opnd C j (1-side)), ∃ l : Fin 13, u = Fin.natAdd 13 l)
    (sound : ∀ w < 26+C.gates.length, ∀ u ∈ S w, val C (List.ofFn (singletonBits u)) w = true)
    (context : PlaneSet → Bool)
    (override : ∀ X Y : PlaneSet, ∀ z : Bool,
      (overrideWires (26+j) z (incidenceInput X Y) C.gates).getD C.output false =
        (offValue C (26+j) X Y || (z && context X))) :
    ∀ u v, demand C (26+j) u v →
      (u ∈ S (opnd C j side) ∨ v ∈ S (opnd C j side)) →
      (u ∈ S (opnd C j (1-side)) ∨ v ∈ S (opnd C j (1-side))) →
      starOnLeaves (S (opnd C j (1-side))) (Fin.castAdd 13 p) u v := by
  intro u v used pointTouch lineTouch
  obtain ⟨q, l, _, orientation, path, _⟩ := used
  have different (r s : Fin 13) : Fin.natAdd 13 s ≠ Fin.castAdd 13 r := by
    intro eq
    have h := congrArg Fin.val eq
    simp at h
    have := r.isLt
    omega
  have same : q = p := by
    rw [guard] at pointTouch
    simp only [Finset.mem_singleton] at pointTouch
    rcases orientation with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases pointTouch with eq | eq
      · exact Fin.ext (congrArg (fun x : Fin 26 => x.val) eq)
      · exact (different p l eq).elim
    · rcases pointTouch with eq | eq
      · exact (different p l eq).elim
      · exact Fin.ext (congrArg (fun x : Fin 26 => x.val) eq)
  subst q
  have active := enabledDegreeTwoContext C ao computes valid degree bound context override {p} {l} path
  have ptEarlier := opndBound ao valid side
  have lnEarlier := opndBound ao valid (1-side)
  have zeroPoint : val C (List.ofFn (singletonBits (Fin.castAdd 13 p))) (opnd C j side) = true :=
    sound (opnd C j side) (by omega) _ (by simp [guard])
  have mono : Monotone2 C := fun g hg => ⟨ao.1 g hg, (ao.2.2 g hg).le⟩
  have allAdj (x : Fin 26) (hx : x ∈ S (opnd C j (1-side))) : planeGraph.Adj (Fin.castAdd 13 p) x := by
    obtain ⟨m, rfl⟩ := lines x hx
    have zeroLine := sound _ (by omega : opnd C j (1-side) < 26+C.gates.length) (Fin.natAdd 13 m) hx
    let pair := pairBits (Fin.castAdd 13 p) (Fin.natAdd 13 m)
    have containsPoint : ∀ z, singletonBits (Fin.castAdd 13 p) z = true → pair z = true := by
      intro z on
      have eq : z = Fin.castAdd 13 p := by simpa [singletonBits] using on
      simp [pair, pairBits, eq]
    have containsLine : ∀ z, singletonBits (Fin.natAdd 13 m) z = true → pair z = true := by
      intro z on
      have eq : z = Fin.natAdd 13 m := by simpa [singletonBits] using on
      simp [pair, pairBits, eq]
    have pointOn := PEqualNP.Outside.L_meta_19006.Helpers.wires_mono C mono _ _ containsPoint _ zeroPoint
    have lineOn := PEqualNP.Outside.L_meta_19006.Helpers.wires_mono C mono _ _ containsLine _ zeroLine
    have both : wireValue C (26+j) {p} {m} = true := (signalOperands C ao valid andOp {p} {m}).mpr (by
      change val C (List.ofFn pair) (opnd C j side) = true at pointOn
      change val C (List.ofFn pair) (opnd C j (1-side)) = true at lineOn
      dsimp [pair] at pointOn lineOn
      rw [pairIncidence] at pointOn lineOn
      intro b
      fin_cases side <;> fin_cases b <;> first | exact pointOn | exact lineOn)
    have h := override {p} {m} true
    have orig := overrideWithOriginalValue C (incidenceInput {p} {m}) (26+j)
    change overrideWires (26+j) (wireValue C (26+j) {p} {m}) (incidenceInput {p} {m}) C.gates = _ at orig
    rw [both] at orig
    rw [orig] at h
    change C.eval (incidenceInput {p} {m}) = _ at h
    rw [computes, active, Bool.true_and, Bool.or_true] at h
    refine (planeGraphIncidence _ _).mpr ⟨p, m, ?_, Or.inl ⟨rfl, rfl⟩⟩
    simpa [incidenceFun] using h
  have noPoint : Fin.castAdd 13 p ∉ S (opnd C j (1-side)) := by
    intro h
    obtain ⟨m, eq⟩ := lines _ h
    exact different p m eq.symm
  refine ⟨allAdj, ?_⟩
  rcases orientation with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, lineTouch.resolve_left noPoint⟩
  · exact Or.inr ⟨rfl, lineTouch.resolve_right noPoint⟩

#print axioms cleanStarWitness
#print axioms sharedLineStarWitness
#print axioms singlePointOperandStar

end PG3StarWitness

namespace PG3DisjointLineLower

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_5869 (opndBound gateAt_mem gateAt_eq binaryInputs)
open PEqualNP.Outside.L_meta_19026_clean PEqualNP.Outside.L_meta_19026_context
open PG3RawLineContext PG3NormalizedLeaf PG3EnabledPath PG3DemandModel PG3CountExceptions
open PG3SilentDegree PG3ReducedAlias PG3CountStars PG3LocalBirth PG3StarWitness

theorem lowerWithLineExceptions (C : Circuit) (ao : IsAO2 26 C)
    (distinct : ∀ g ∈ C.gates, g.inputs.Nodup) (computes : ComputesIncidence singerLines3 C)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2) (outputValid : C.output < 26+C.gates.length)
    (allDegrees : ∀ j < C.gates.length, (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 ≤ 2)
    (exceptional : ℕ → Bool)
    (ordinary : ∀ j < C.gates.length, (gateAt C j).op = GateOp.and → exceptional j = false →
      ∀ u ∈ support C (opnd C j 0), ∀ v ∈ support C (opnd C j 1), wireIncident u v)
    (exceptions : ∀ j < C.gates.length, (gateAt C j).op = GateOp.and → exceptional j = true →
      (Disjoint (support C (opnd C j 0)) (support C (opnd C j 1)) ∨
        2 ≤ (rawLineSupport C (opnd C j 0) ∩ rawLineSupport C (opnd C j 1)).card ∨
        (enabledSingletons C j).card ≤ 1) ∧
      ∀ b : Fin 2, ∀ u ∈ support C (opnd C j b), ∃ l : Fin 13, u = Fin.natAdd 13 l) : 64 ≤ C.size := by
  classical
  let N := 26+C.gates.length
  let a (w : ℕ) := opnd C (w-26) 0
  let b (w : ℕ) := opnd C (w-26) 1
  let A (w : ℕ) := modelAnd 26 C.gates (w+1)
  let ex (w : ℕ) := exceptional (w-26)
  let coverOnly (w : ℕ) := decide (ex w = true ∧ Disjoint (support C (a w)) (support C (b w)))
  let d (j : ℕ) := (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0
  let ctx (j : ℕ) : PlaneSet → Bool := if h : d j = 2 then
    Classical.choose (pointOverrideDecomposition C ao h bound) else fun _ => false
  have ctxOverride (j : ℕ) (degree : d j = 2) (X Y : PlaneSet) (z : Bool) :
      (overrideWires (26+j) z (incidenceInput X Y) C.gates).getD C.output false =
        (offValue C (26+j) X Y || (z && ctx j X)) := by
    simpa only [ctx, dite_eq_left degree] using Classical.choose_spec (pointOverrideDecomposition C ao degree bound) X Y z
  have ctxOutput (j : ℕ) (degree : d j = 2) (X Y : PlaneSet) : C.eval (incidenceInput X Y) =
      (offValue C (26+j) X Y || (wireValue C (26+j) X Y && ctx j X)) := by
    have h := ctxOverride j degree X Y (wireValue C (26+j) X Y)
    unfold PG3RawLineContext.wireValue at h
    rwa [overrideWithOriginalValue] at h
  let extra (w : ℕ) : Finset (Fin 26) :=
    ((Finset.univ.filter fun p : Fin 13 => ctx (w-26) {p} = true).image (Fin.castAdd 13))
  have index (w : ℕ) (lo : 26 ≤ w) : 26+(w-26) = w := by omega
  have valid (w : ℕ) (hi : w < N) (lo : 26 ≤ w) : w-26 < C.gates.length := by dsimp [N] at hi; omega
  have kind (w : ℕ) (lo : 26 ≤ w) (hi : w < N) : A w = true ↔ (gateAt C (w-26)).op = GateOp.and := by
    have idx : w+1 = 27+(w-26) := by omega
    simpa only [A, idx] using modelAndIff C ao distinct (valid w hi lo)
  have supportEq (w : ℕ) (lo : 26 ≤ w) (hi : w < N) :
      support C w = if A w then ∅ else support C (a w) ∪ support C (b w) := by
    have h := supportOfGate C ao (valid w hi lo)
    have ix : 27+(w-26) = w+1 := by omega
    simpa only [index w lo, ix, A, a, b] using h
  have rootSupport : support C C.output = ∅ := by
    simpa only [support, clampWire, ite_eq_left outputValid] using noOutputLeaves C ao computes
  have ordinaryOr (w : ℕ) (lo : 26 ≤ w) (hi : w < N) (op : A w = false) : (gateAt C (w-26)).op = GateOp.or := by
    apply (ao.1 _ (gateAt_mem (valid w hi lo))).resolve_left
    intro andOp
    exact Bool.false_ne_true (op.symm.trans ((kind w lo hi).mpr andOp))
  have rangeCount : ((Finset.range N).filter (fun w => 26 ≤ w)).card ≤ C.size := by
    have eq : (Finset.range N).filter (fun w => 26 ≤ w) = Finset.Ico 26 N := by ext w; simp [and_comm]
    rw [eq, Nat.card_Ico]
    simp [N, Circuit.size]
  have degreeFromRaw (j : ℕ) (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
      (rawLeft : (rawLineSupport C (opnd C j 0)).Nonempty)
      (rawRight : (rawLineSupport C (opnd C j 1)).Nonempty) : d j = 2 := by
    have leftDegree := rawLineSupportDegreePositive C rawLeft
    have rightDegree := rawLineSupportDegreePositive C rawRight
    obtain ⟨l, r, operands⟩ := binaryInputs ao valid
    have gateDegree := degreeWithEarlierOperands C 26 (Finset.Ico 13 26) valid (fun w member =>
      ao.2.1 j valid w (by simpa only [gateAt_eq valid] using member))
    rw [← gateAt_eq valid] at gateDegree
    simp only [Gate.lineDegree, andOp, ite_true, operands, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero] at gateDegree
    simp [opnd, operands] at leftDegree rightDegree
    change 1 ≤ (C.lineDegrees 26 (Finset.Ico 13 26)).getD l 0 at leftDegree
    change 1 ≤ (C.lineDegrees 26 (Finset.Ico 13 26)).getD r 0 at rightDegree
    have limit := allDegrees j valid
    change (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2
    omega
  have largeSides (j : ℕ) (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
      (exception : exceptional j = true) (left : 1 < (support C (opnd C j 0)).card)
      (right : 1 < (support C (opnd C j 1)).card) : d j = 2 ∧
        2 ≤ (rawLineSupport C (opnd C j 0)).card ∧ 2 ≤ (rawLineSupport C (opnd C j 1)).card := by
    have raw (b : Fin 2) (large : 1 < (support C (opnd C j b)).card) :
        2 ≤ (rawLineSupport C (opnd C j b)).card := by
      have earlier := opndBound ao valid b
      exact (show 2 ≤ (support C (opnd C j b)).card from large).trans
        (rawLineSupportCard C ao distinct (by omega) ((exceptions j valid andOp exception).2 b))
    have rawLeft := raw 0 left
    have rawRight := raw 1 right
    exact ⟨degreeFromRaw j valid andOp (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)),
      rawLeft, rawRight⟩
  have noPoint {j : ℕ} (pure : ∀ b : Fin 2, ∀ u ∈ support C (opnd C j b), ∃ l : Fin 13, u = Fin.natAdd 13 l)
      (p : Fin 13) (b : Fin 2) : Fin.castAdd 13 p ∉ support C (opnd C j b) := by
    intro m
    obtain ⟨l, eq⟩ := pure b _ m
    have vals := congrArg Fin.val eq
    simp at vals
    have := p.isLt
    omega
  have onePoint (w : ℕ) (lo : 26 ≤ w) (hi : w < N) (op : A w = true)
      (lineEx : ex w = true) (edgeGate : coverOnly w = false) : d (w-26) = 2 ∧
        (Finset.univ.filter (fun p : Fin 13 => ctx (w-26) {p} = true)).card ≤ 1 := by
    have andOp := (kind w lo hi).mp op
    have overlap : ¬ Disjoint (support C (a w)) (support C (b w)) := by
      intro disjoint
      have h : coverOnly w = true := decide_eq_true ⟨lineEx, disjoint⟩
      exact Bool.false_ne_true (edgeGate.symm.trans h)
    have together : ∃ u, u ∈ support C (a w) ∧ u ∈ support C (b w) := by
      by_contra! separate
      exact overlap (Finset.disjoint_left.mpr separate)
    obtain ⟨u, left, right⟩ := together
    obtain ⟨l, rfl⟩ := (exceptions (w-26) (valid w hi lo) andOp lineEx).2 0 u left
    have leftEarlier := opndBound ao (valid w hi lo) 0
    have rightEarlier := opndBound ao (valid w hi lo) 1
    rw [supportEqualsOrIn C ao distinct (a w) ((leftEarlier.trans_le (index w lo).le).trans hi)] at left
    rw [supportEqualsOrIn C ao distinct (b w) ((rightEarlier.trans_le (index w lo).le).trans hi)] at right
    have leafA : l ∈ rawLineSupport C (opnd C (w-26) 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, left⟩
    have leafB : l ∈ rawLineSupport C (opnd C (w-26) 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, right⟩
    have degree := degreeFromRaw (w-26) (valid w hi lo) andOp ⟨l, leafA⟩ ⟨l, leafB⟩
    refine ⟨degree, ?_⟩
    rcases (exceptions (w-26) (valid w hi lo) andOp lineEx).1.resolve_left overlap with shared | small
    · exact onePointSingletonForSharedLines C ao computes (valid w hi lo) andOp shared
        (ctx (w-26)) (ctxOutput (w-26) degree)
    · have mono : Monotone2 C := fun g hg => ⟨ao.1 g hg, (ao.2.2 g hg).le⟩
      exact (enabledSingletons_eq C mono computes (w-26) (ctx (w-26)) (ctxOverride (w-26) degree)) ▸ small
  have aEarlier (w : ℕ) (lo : 26 ≤ w) (hi : w < N) : a w < w :=
    (opndBound ao (valid w hi lo) 0).trans_le (index w lo).le
  have bEarlier (w : ℕ) (lo : 26 ≤ w) (hi : w < N) : b w < w :=
    (opndBound ao (valid w hi lo) 1).trans_le (index w lo).le
  have branchOr (w : ℕ) (u v : Fin 26) (lo : 26 ≤ w) (hi : w < N) (op : A w = false) (used : demand C w u v) :
      demand C (a w) u v ∨ demand C (b w) u v :=
    demandAtOr C ao (valid w hi lo) (ordinaryOr w lo hi op) (by rwa [index w lo])
  have branchAnd (w : ℕ) (u v : Fin 26) (lo : 26 ≤ w) (hi : w < N) (op : A w = true) (used : demand C w u v) :
      demand C (a w) u v ∧ demand C (b w) u v := by
    have atGate : demand C (26+(w-26)) u v := by rwa [index w lo]
    exact ⟨demandAtAnd C ao (valid w hi lo) ((kind w lo hi).mp op) atGate 0,
      demandAtAnd C ao (valid w hi lo) ((kind w lo hi).mp op) atGate 1⟩
  have chooseStar : ∀ w, ∃ center : Fin 26, ∃ side : Fin 2,
      26 ≤ w → w < N → A w = true → coverOnly w = false → ∀ u v,
      demand C w u v → (u ∈ support C (a w) ∨ v ∈ support C (a w)) →
      (u ∈ support C (b w) ∨ v ∈ support C (b w)) →
      starContains C center (opnd C (w-26) side) u v := by
    intro w
    by_cases good : 26 ≤ w ∧ w < N ∧ A w = true ∧ coverOnly w = false
    · obtain ⟨lo, hi, op, edgeGate⟩ := good
      have andOp := (kind w lo hi).mp op
      cases exGate : ex w with
      | false =>
        obtain ⟨c, side, star⟩ := cleanStarWitness C (w-26) (ordinary (w-26) (valid w hi lo) andOp exGate)
        exact ⟨c, side, fun _ _ _ _ u v _ => star u v⟩
      | true =>
        obtain ⟨degree, small⟩ := onePoint w lo hi op exGate edgeGate
        have pure := (exceptions (w-26) (valid w hi lo) andOp exGate).2
        obtain ⟨c, side, star⟩ := sharedLineStarWitness C ao distinct computes (valid w hi lo) andOp degree bound pure
          (ctx (w-26)) (ctxOverride (w-26) degree) small
        exact ⟨c, side, fun _ _ _ _ u v d => star u v (by rwa [index w lo])⟩
    · exact ⟨0, 0, fun lo hi op edgeGate => (good ⟨lo, hi, op, edgeGate⟩).elim⟩
  choose center side stars using chooseStar
  let source (w : ℕ) := opnd C (w-26) (side w)
  have rootH (u v : Fin 26) (h : planeGraph.Adj u v) : demand C C.output u v :=
    rootDemand C computes ((planeGraphIncidence u v).mp h)
  have inH (w : ℕ) (u v : Fin 26) (lo : w < 26) (used : demand C w u v) :
    u ∈ support C w ∨ v ∈ support C w := demandAtInput C lo used
  have orS (w : ℕ) (lo : 26 ≤ w) (hi : w < N) (op : A w = false) :
      support C w = support C (a w) ∪ support C (b w) := by rw [supportEq w lo hi, op]; rfl
  have starCover (u v : Fin 26) (adjacent : planeGraph.Adj u v) : ∃ w, 26 ≤ w ∧ w < N ∧ A w = true ∧
      coverOnly w = false ∧ source w < N ∧ starContains C (center w) (source w) u v := by
    obtain ⟨w, lo, hi, op, used, _, _, left, right⟩ := birthAtTwoInputs 26 26 N C.output (support C) (demand C) a b A u v
      outputValid (rootH u v adjacent) (by simp [rootSupport]) (by simp [rootSupport]) inH aEarlier bEarlier orS branchOr branchAnd
    have paid : coverOnly w = false := by
      apply Bool.eq_false_of_not_eq_true
      intro coverGate
      have data : ex w = true ∧ Disjoint (support C (a w)) (support C (b w)) := of_decide_eq_true coverGate
      have pure := (exceptions (w-26) (valid w hi lo) ((kind w lo hi).mp op) data.1).2
      obtain ⟨p, l, _, orientation, _, _⟩ := used
      have separate := Finset.disjoint_left.mp data.2
      rcases orientation with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact separate (left.resolve_left (noPoint pure p 0)) (right.resolve_left (noPoint pure p 1))
      · exact separate (left.resolve_right (noPoint pure p 0)) (right.resolve_right (noPoint pure p 1))
    have earlier := opndBound ao (valid w hi lo) (side w)
    exact ⟨w, lo, hi, op, paid, (earlier.trans_le (index w lo).le).trans hi, stars w lo hi op paid u v used left right⟩
  have singleSide (w : ℕ) (lo : 26 ≤ w) (hi : w < N) (op : A w = true) (exGate : ex w = false) :
      (support C (a w)).card ≤ 1 ∨ (support C (b w)).card ≤ 1 := by
    by_contra! large
    obtain ⟨u, hu, v, hv, different⟩ := Finset.one_lt_card.mp large.1
    obtain ⟨p, hp, q, hq, unequal⟩ := Finset.one_lt_card.mp large.2
    have join (x y : Fin 26) (hx : x ∈ support C (a w)) (hy : y ∈ support C (b w)) : planeGraph.Adj x y :=
      (planeGraphIncidence _ _).mpr (ordinary (w-26) (valid w hi lo) ((kind w lo hi).mp op) exGate x hx y hy)
    exact planeGraphNoRectangle u p v q different unequal ⟨join u p hu hp, (join v p hv hp).symm,
      join v q hv hq, (join u q hu hq).symm⟩
  have counted : ∃ T : Finset (Fin 26), (∀ u v, planeGraph.Adj u v → u ∈ T ∨ v ∈ T) ∧
      planeGraph.edgeFinset.card + T.card ≤ C.size+1 := by
    refine countWithAssignedStars 26 26 N C.output C.size planeGraph
      (support C) extra (demand C) a b A ex coverOnly center source planeGraphNoRectangle outputValid rootSupport rootH
      (fun w lo => by rw [support, leaves_input _ _ _ lo]; simp)
      inH aEarlier bEarlier orS branchOr branchAnd
      (fun w lo hi op => by rw [supportEq w lo hi, op]; simp)
      singleSide ?_ starCover ?_ ?_ Fin.val Fin.isLt (fun u => by simp [support, leaves_input _ _ _ u.isLt]) rangeCount
    · intro w lo hi op edgeGate lineGate
      exact Finset.card_image_le.trans (onePoint w lo hi op lineGate edgeGate).2
    · intro w u v lo hi op extraGate left right used
      have degree := (largeSides (w-26) (valid w hi lo) ((kind w lo hi).mp op) extraGate left right).1
      obtain ⟨p, l, _, orientation, path, _⟩ := used
      have active := enabledDegreeTwoContext C ao computes (valid w hi lo) degree bound (ctx (w-26))
        (ctxOverride (w-26) degree) {p} {l} (by rwa [index w lo])
      have hasPoint : Fin.castAdd 13 p ∈ extra w := Finset.mem_image.mpr
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, active⟩, rfl⟩
      rcases orientation with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl hasPoint
      · exact Or.inr hasPoint
    · intro w lo hi op extraGate largeLeft largeRight
      obtain ⟨degree, left, right⟩ := largeSides (w-26) (valid w hi lo) ((kind w lo hi).mp op) extraGate largeLeft largeRight
      exact Finset.card_image_le.trans (twoPointSingletonsForContext C ao computes (valid w hi lo)
        ((kind w lo hi).mp op) left right (ctx (w-26)) (ctxOutput (w-26) degree))
  obtain ⟨T, cover, cost⟩ := counted
  rw [planeGraphEdges] at cost
  have minimum := planeGraphCover T cover
  omega

def disjointLineOperands (C : Circuit) (j : ℕ) : Prop :=
  Disjoint (support C (opnd C j 0)) (support C (opnd C j 1)) ∧
  ∀ b : Fin 2, ∀ u ∈ support C (opnd C j b), ∃ l : Fin 13, u = Fin.natAdd 13 l

def lineLeavesHandledByCount (C : Circuit) (j : ℕ) : Prop :=
  (Disjoint (support C (opnd C j 0)) (support C (opnd C j 1)) ∨
    2 ≤ (rawLineSupport C (opnd C j 0) ∩ rawLineSupport C (opnd C j 1)).card ∨
    (enabledSingletons C j).card ≤ 1) ∧
  ∀ b : Fin 2, ∀ u ∈ support C (opnd C j b), ∃ l : Fin 13, u = Fin.natAdd 13 l

def incidentLeaves (C : Circuit) (j : ℕ) : Prop :=
  ∀ u ∈ support C (opnd C j 0), ∀ v ∈ support C (opnd C j 1), wireIncident u v

def hasUnhandledAnd (C : Circuit) : Prop :=
  ∃ j < C.gates.length, (gateAt C j).op = GateOp.and ∧
    ¬ incidentLeaves C j ∧ ¬ lineLeavesHandledByCount C j

theorem lowerWithDisjointLineExceptions (C : Circuit) (ao : IsAO2 26 C)
    (distinct : ∀ g ∈ C.gates, g.inputs.Nodup) (computes : ComputesIncidence singerLines3 C)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2) (outputValid : C.output < 26+C.gates.length)
    (allDegrees : ∀ j < C.gates.length, (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 ≤ 2)
    (exceptional : ℕ → Bool)
    (ordinary : ∀ j < C.gates.length, (gateAt C j).op = GateOp.and → exceptional j = false → incidentLeaves C j)
    (exceptions : ∀ j < C.gates.length, (gateAt C j).op = GateOp.and → exceptional j = true →
      disjointLineOperands C j) : 64 ≤ C.size :=
  lowerWithLineExceptions C ao distinct computes bound outputValid allDegrees exceptional ordinary (fun j h op ex =>
    ⟨Or.inl (exceptions j h op ex).1, (exceptions j h op ex).2⟩)

theorem lowerFromUnhandledAnd
    (exception : ∀ C : Circuit, IsAO2 26 C → (∀ g ∈ C.gates, g.inputs.Nodup) →
      ComputesIncidence singerLines3 C → C.lineDeg 26 (Finset.Ico 13 26) = 2 →
      C.output + 1 = 26 + C.size → C.size ≤ 63 →
      (∀ j < C.gates.length, ∃ p l : Fin 13, p ∈ singerLines3 l ∧ offValue C (26+j) {p} {l} = false) →
      (∀ j < C.gates.length, (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 ≤ 2) →
      hasUnhandledAnd C → False) :
    ∀ C : Circuit, Monotone2 C → ComputesIncidence singerLines3 C →
      HasLineDegree 26 (Finset.Ico 13 26) C 2 → 64 ≤ C.size := by
  classical
  apply lowerFromRestrictedDirty
  intro C ao distinct computes degree rooted small _ necessary gateDegrees _ _ _ _ _
  by_cases unhandled : hasUnhandledAnd C
  · exact exception C ao distinct computes degree rooted small necessary gateDegrees unhandled
  · let exceptional (j : ℕ) := decide (¬ incidentLeaves C j)
    have outValid : C.output < 26+C.gates.length := by
      change C.output < 26+C.size
      omega
    have lower := lowerWithLineExceptions C ao distinct computes degree.le outValid gateDegrees exceptional
      (fun j _ _ clean => by
        have h : ¬ ¬ incidentLeaves C j := decide_eq_false_iff_not.mp clean
        exact Classical.byContradiction h)
      (fun j valid andOp ex => by
        have dirty : ¬ incidentLeaves C j := of_decide_eq_true ex
        by_contra fail
        exact unhandled ⟨j, valid, andOp, dirty, fail⟩)
    omega

#print axioms lowerWithLineExceptions
#print axioms lowerWithDisjointLineExceptions
#print axioms lowerFromUnhandledAnd

end PG3DisjointLineLower

namespace PG3FirstPointAnd

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_19026_clean
open PEqualNP.Outside.L_meta_5869 (gateAt_eq gateAt_mem inputsAsOpnd opndBound opndMem val val_or val_ofFn)
open PG3RawLineContext PG3DemandModel PG3SilentDegree PG3SilentGate PG3EssentialPair PG3EssentialOr PG3TwoPointDisjunction

theorem pointWireBeforeFirstAnd (C : Circuit) (ao : IsAO2 26 C) (distinct : ∀ g ∈ C.gates, g.inputs.Nodup)
    (j : ℕ) (valid : j < C.gates.length)
    (first : ∀ k < j, (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+k) 0 = 0 → (gateAt C k).op ≠ GateOp.and)
    (X Y : PlaneSet) : ∀ w < 26+j, (C.lineDegrees 26 (Finset.Ico 13 26)).getD w 0 = 0 →
      (wireValue C w X Y = true ↔ ∃ p ∈ X, Fin.castAdd 13 p ∈ support C w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro available zero
    by_cases raw : w < 26
    · have isPoint : w < 13 := by
        by_contra! line
        rw [degreeOfRawInput C 26 (Finset.Ico 13 26) raw, ite_eq_left (Finset.mem_Ico.mpr ⟨line,raw⟩)] at zero
        omega
      let p : Fin 13 := ⟨w,isPoint⟩
      change val C (incidenceInput X Y) (Fin.castAdd 13 p).val = true ↔ _
      rw [← incidenceBits_eq, val_ofFn, incidenceBits_point, decide_eq_true_eq, support, leaves_input _ _ _ raw]
      constructor
      · exact fun h => ⟨p, h, Finset.mem_singleton_self _⟩
      · rintro ⟨q, mem, eq⟩
        have h := congrArg (fun x : Fin 26 => x.val) (Finset.mem_singleton.mp eq)
        have qp : q = p := Fin.ext h
        rwa [qp] at mem
    · obtain ⟨k, rfl⟩ : ∃ k, w = 26+k := ⟨w-26, by omega⟩
      have before : k < j := by omega
      have gate := before.trans valid
      have notAnd := first k before zero
      have orOp := (ao.1 _ (gateAt_mem gate)).resolve_left notAnd
      have notModel : ¬ modelAnd 26 C.gates (27+k) = true := fun h => notAnd ((modelAndIff C ao distinct gate).mp h)
      have smaller (b : Fin 2) : wireValue C (opnd C k b) X Y = true ↔
          ∃ p ∈ X, Fin.castAdd 13 p ∈ support C (opnd C k b) := by
        have earlier := opndBound ao gate b
        have degree := degreeOfOperand C 26 (Finset.Ico 13 26) gate earlier
          (by simpa only [gateAt_eq gate] using opndMem ao gate b)
        exact ih _ earlier (earlier.trans available) (Nat.eq_zero_of_le_zero (degree.trans zero.le))
      change val C (incidenceInput X Y) (26+k) = true ↔ _
      have len : (incidenceInput X Y).length = 26 := by simp [incidenceInput]
      rw [val_or len gate orOp, supportOfGate C ao gate, ite_eq_right notModel]
      constructor
      · rintro ⟨u, mem, _, on⟩
        obtain ⟨b, rfl⟩ := inputsAsOpnd ao gate mem
        obtain ⟨p, inX, leaf⟩ := (smaller b).mp on
        refine ⟨p, inX, Finset.mem_union.mpr ?_⟩
        fin_cases b
        · exact Or.inl leaf
        · exact Or.inr leaf
      · rintro ⟨p, inX, leaf⟩
        rcases Finset.mem_union.mp leaf with left | right
        · exact ⟨_, opndMem ao gate 0, opndBound ao gate 0, (smaller 0).mpr ⟨p,inX,left⟩⟩
        · exact ⟨_, opndMem ao gate 1, opndBound ao gate 1, (smaller 1).mpr ⟨p,inX,right⟩⟩

theorem firstPointAndHasIncomparableSupports (C : Circuit) (ao : IsAO2 26 C)
    (distinct : ∀ g ∈ C.gates, g.inputs.Nodup) (computes : ComputesIncidence singerLines3 C)
    {j : ℕ} (valid : j < C.gates.length) (op : (gateAt C j).op = GateOp.and)
    (first : ∀ k < j, (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+k) 0 = 0 → (gateAt C k).op ≠ GateOp.and)
    (zero : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 0)
    (many : 3 ≤ (essentialPoints C j).card)
    (noCopy : ∀ w < 26+j, (C.lineDegrees 26 (Finset.Ico 13 26)).getD w 0 ≤
      (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 →
      ¬ ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) = (replaceGate C j (copyWire w)).eval (incidenceInput X Y)) :
    let L := support C (opnd C j 0)
    let R := support C (opnd C j 1)
    3 ≤ (L ∩ R).card ∧ ¬ L ⊆ R ∧ ¬ R ⊆ L ∧ 4 ≤ L.card ∧ 4 ≤ R.card := by
  let L := support C (opnd C j 0)
  let R := support C (opnd C j 1)
  let d (w : ℕ) := (C.lineDegrees 26 (Finset.Ico 13 26)).getD w 0
  have sum : d (26+j) = d (opnd C j 0) + d (opnd C j 1) := degreeOfAnd C ao valid op
  have zeroParent : d (26+j) = 0 := zero
  have allZero (b : Fin 2) : d (opnd C j b) = 0 := by
    fin_cases b
    · change d (opnd C j 0) = 0; omega
    · change d (opnd C j 1) = 0; omega
  have exactWire (b : Fin 2) (X Y : PlaneSet) : wireValue C (opnd C j b) X Y = true ↔
      ∃ p ∈ X, Fin.castAdd 13 p ∈ support C (opnd C j b) :=
    pointWireBeforeFirstAnd C ao distinct j valid first X Y _ (opndBound ao valid b) (allZero b)
  have included : (essentialPoints C j).image (Fin.castAdd 13) ⊆ L ∩ R := by
    intro u mem
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨l, incident, off⟩ := (memEssentialPoints C j p).mp hp
    have on := (signalOperands C ao valid op {p} {l}).mp (essentialSignalTrue C computes j p l incident off)
    have leaf (b : Fin 2) : Fin.castAdd 13 p ∈ support C (opnd C j b) := by
      obtain ⟨q, mem, hq⟩ := (exactWire b {p} {l}).mp (on b)
      rwa [Finset.mem_singleton.mp mem] at hq
    exact Finset.mem_inter.mpr ⟨leaf 0, leaf 1⟩
  have injective : Function.Injective (Fin.castAdd 13 : Fin 13 → Fin 26) := by
    intro p q eq
    exact Fin.ext (congrArg (fun x : Fin 26 => x.val) eq)
  have large : 3 ≤ (L ∩ R).card := by
    have ge := Finset.card_le_card included
    rw [Finset.card_image_of_injective _ injective] at ge
    exact many.trans ge
  have noSubset (b : Fin 2) : ¬ support C (opnd C j b) ⊆ support C (opnd C j (1-b)) := by
    intro sub
    have earlier := opndBound ao valid b
    have order : d (opnd C j b) ≤ d (26+j) := by rw [allZero b, zeroParent]
    have mono : Monotone2 C := fun g hg => ⟨ao.1 g hg, (ao.2.2 g hg).le⟩
    apply noCopy (opnd C j b) earlier order
    refine copyPreservesIfDominated C mono computes valid earlier ?_ ?_
    · intro X Y source
      obtain ⟨p, hp, mem⟩ := (exactWire b X Y).mp source
      have other : wireValue C (opnd C j (1-b)) X Y = true := (exactWire (1-b) X Y).mpr ⟨p,hp,sub mem⟩
      apply (signalOperands C ao valid op X Y).mpr
      intro side
      fin_cases b <;> fin_cases side <;> first | exact source | exact other
    · intro p l inc off
      exact (signalOperands C ao valid op {p} {l}).mp (essentialSignalTrue C computes j p l inc off) b
  have noLeft : ¬ L ⊆ R := noSubset 0
  have noRight : ¬ R ⊆ L := noSubset 1
  have smallerL : L ∩ R ⊂ L := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun eq =>
    noLeft (eq ▸ Finset.inter_subset_right)⟩
  have smallerR : L ∩ R ⊂ R := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun eq =>
    noRight (eq ▸ Finset.inter_subset_left)⟩
  have leftCount := Finset.card_lt_card smallerL
  have rightCount := Finset.card_lt_card smallerR
  change 3 ≤ (L ∩ R).card ∧ ¬ L ⊆ R ∧ ¬ R ⊆ L ∧ 4 ≤ L.card ∧ 4 ≤ R.card
  exact ⟨large, noLeft, noRight, by omega, by omega⟩

#print axioms pointWireBeforeFirstAnd
#print axioms firstPointAndHasIncomparableSupports

end PG3FirstPointAnd

namespace PG3GuardedLineSupport

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_5869 (gateAt_eq opndBound opndMem val)
open PEqualNP.Outside.L_meta_19026_clean PEqualNP.Outside.L_meta_19026_context
open PG3RawLineContext PG3EssentialPair PG3EssentialOr PG3SilentGate PG3SilentDegree PG3ZeroDegree PG3TwoPointDisjunction
open PG3DemandModel PG3EnabledPath

def acceptedLineSingletons (C : Circuit) (w : ℕ) : PlaneSet :=
  Finset.univ.filter fun l : Fin 13 => wireValue C w ∅ {l} = true

theorem guardPointOnEveryAcceptedLine (C : Circuit) (ao : IsAO2 26 C)
    (computes : ComputesIncidence singerLines3 C) {j : ℕ} (valid : j < C.gates.length)
    (op : (gateAt C j).op = GateOp.and) (guard : Fin 2)
    (zero : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (opnd C j guard) 0 = 0)
    (context : PlaneSet → Bool)
    (decompose : ∀ X Y : PlaneSet, C.eval (incidenceInput X Y) =
      (offValue C (26+j) X Y || (wireValue C (26+j) X Y && context X)))
    (p l : Fin 13) (gateOn : wireValue C (26+j) {p} {l} = true) (active : context {p} = true) :
    p ∈ commonPoints (acceptedLineSingletons C (opnd C j (1-guard))) := by
  classical
  have guardOn := (signalOperands C ao valid op {p} {l}).mp gateOn guard
  have earlier := opndBound ao valid guard
  have allLines (Y : PlaneSet) : wireValue C (opnd C j guard) {p} Y = true :=
    (zeroDegreeIgnoresLines C ao {p} {l} Y _ (by omega) zero).symm.trans guardOn
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro m accepted
  have lineOn : wireValue C (opnd C j (1-guard)) {p} {m} = true := by
    have alone : wireValue C (opnd C j (1-guard)) ∅ {m} = true := (Finset.mem_filter.mp accepted).2
    exact wireMonotone C ao (Finset.empty_subset {p}) (Finset.Subset.refl {m}) _ alone
  have both : wireValue C (26+j) {p} {m} = true := by
    apply (signalOperands C ao valid op {p} {m}).mpr
    intro b
    fin_cases guard <;> fin_cases b <;> first | exact allLines {m} | exact lineOn
  have accepts := decompose {p} {m}
  rw [both, active, Bool.true_and, Bool.or_true, computes] at accepts
  simpa [incidenceFun] using accepts

theorem essentialPointsOnGuardedLines (C : Circuit) (ao : IsAO2 26 C)
    (computes : ComputesIncidence singerLines3 C) {j : ℕ} (valid : j < C.gates.length)
    (op : (gateAt C j).op = GateOp.and)
    (degree : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2) (guard : Fin 2)
    (zero : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (opnd C j guard) 0 = 0) :
    essentialPoints C j ⊆ commonPoints (acceptedLineSingletons C (opnd C j (1-guard))) := by
  obtain ⟨context, decompose⟩ := pointDecomposition C ao degree bound
  intro p mem
  obtain ⟨l, incident, off⟩ := (memEssentialPoints C j p).mp mem
  have gateOn := essentialSignalTrue C computes j p l incident off
  have active : context {p} = true := by
    have eq := decompose {p} {l}
    rw [off, gateOn, Bool.false_or, Bool.true_and, computes] at eq
    exact eq.symm.trans (by simpa [incidenceFun] using incident)
  exact guardPointOnEveryAcceptedLine C ao computes valid op guard zero context decompose p l gateOn active

theorem demandTouchesCommonPoint (C : Circuit) (ao : IsAO2 26 C)
    (computes : ComputesIncidence singerLines3 C) {j : ℕ} (valid : j < C.gates.length)
    (op : (gateAt C j).op = GateOp.and)
    (degree : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2) (guard : Fin 2)
    (zero : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (opnd C j guard) 0 = 0)
    {u v : Fin 26} (used : demand C (26+j) u v) :
    let S := commonPoints (acceptedLineSingletons C (opnd C j (1-guard)))
    u ∈ S.image (Fin.castAdd 13) ∨ v ∈ S.image (Fin.castAdd 13) := by
  obtain ⟨p, l, _, orientation, path, on⟩ := used
  obtain ⟨context, override⟩ := pointOverrideDecomposition C ao degree bound
  have active := enabledDegreeTwoContext C ao computes valid degree bound context override {p} {l} path
  have decompose (X Y : PlaneSet) : C.eval (incidenceInput X Y) =
      (offValue C (26+j) X Y || (wireValue C (26+j) X Y && context X)) := by
    have h := override X Y (wireValue C (26+j) X Y)
    unfold PG3RawLineContext.wireValue at h
    rwa [overrideWithOriginalValue] at h
  have common := guardPointOnEveryAcceptedLine C ao computes valid op guard zero context decompose p l on active
  have included : Fin.castAdd 13 p ∈ (commonPoints (acceptedLineSingletons C (opnd C j (1-guard)))).image
      (Fin.castAdd 13) := Finset.mem_image.mpr ⟨p, common, rfl⟩
  rcases orientation with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Or.inl included
  · exact Or.inr included

theorem atMostOneEssentialPointWithTwoGuardedLines (C : Circuit) (ao : IsAO2 26 C)
    (computes : ComputesIncidence singerLines3 C) {j : ℕ} (valid : j < C.gates.length)
    (op : (gateAt C j).op = GateOp.and)
    (degree : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2) (guard : Fin 2)
    (zero : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (opnd C j guard) 0 = 0)
    (many : 2 ≤ (acceptedLineSingletons C (opnd C j (1-guard))).card) :
    (essentialPoints C j).card ≤ 1 :=
  (Finset.card_le_card (essentialPointsOnGuardedLines C ao computes valid op degree bound guard zero)).trans
    (commonPointsAtMostOne _ many)

private theorem lineSingletonInput : ∀ l : Fin 13,
    List.ofFn (singletonBits (Fin.natAdd 13 l)) = incidenceInput (∅ : PlaneSet) {l} := by decide +kernel

theorem largeGuardedLineStar (C : Circuit) (ao : IsAO2 26 C)
    (computes : ComputesIncidence singerLines3 C) {j : ℕ} (valid : j < C.gates.length)
    (op : (gateAt C j).op = GateOp.and)
    (degree : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2) (guard : Fin 2)
    (zero : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (opnd C j guard) 0 = 0)
    (many : 2 ≤ (acceptedLineSingletons C (opnd C j (1-guard))).card)
    (leaves : Finset (Fin 26)) (line : ∀ u ∈ leaves, ∃ l : Fin 13, u = Fin.natAdd 13 l)
    (sound : ∀ u ∈ leaves, val C (List.ofFn (singletonBits u)) (opnd C j (1-guard)) = true) :
    ∃ center : Fin 26, ∀ u v, demand C (26+j) u v → u ∈ leaves ∨ v ∈ leaves →
      PG3StarWitness.starOnLeaves leaves center u v := by
  let common := commonPoints (acceptedLineSingletons C (opnd C j (1-guard)))
  have usedCommon (u v : Fin 26) (used : demand C (26+j) u v) :
      u ∈ common.image (Fin.castAdd 13) ∨ v ∈ common.image (Fin.castAdd 13) :=
    demandTouchesCommonPoint C ao computes valid op degree bound guard zero used
  by_cases nonempty : common.Nonempty
  · obtain ⟨p, hp⟩ := nonempty
    have imageEq : common.image (Fin.castAdd 13) = {Fin.castAdd 13 p} := by
      have imageBound : (common.image (Fin.castAdd 13)).card ≤ common.card := Finset.card_image_le
      have small := imageBound.trans (commonPointsAtMostOne _ many)
      have mem : Fin.castAdd 13 p ∈ common.image (Fin.castAdd 13) := Finset.mem_image.mpr ⟨p,hp,rfl⟩
      exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr mem) (by simpa using small)).symm
    have adjacent (u : Fin 26) (mem : u ∈ leaves) : planeGraph.Adj (Fin.castAdd 13 p) u := by
      obtain ⟨l, rfl⟩ := line u mem
      have active := sound _ mem
      rw [lineSingletonInput] at active
      have h : l ∈ acceptedLineSingletons C (opnd C j (1-guard)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, active⟩
      have atP : p ∈ singerLines3 l := (Finset.mem_filter.mp hp).2 l h
      exact (planeGraphIncidence _ _).mpr ⟨p,l,atP,Or.inl ⟨rfl,rfl⟩⟩
    have noCenter : Fin.castAdd 13 p ∉ leaves := fun h =>
      planeGraph.loopless.irrefl _ (adjacent _ h)
    refine ⟨Fin.castAdd 13 p, fun u v used hits => ⟨adjacent, ?_⟩⟩
    have centers := usedCommon u v used
    rw [imageEq] at centers
    simp only [Finset.mem_singleton] at centers
    rcases centers with rfl | rfl
    · exact Or.inl ⟨rfl,hits.resolve_left noCenter⟩
    · exact Or.inr ⟨rfl,hits.resolve_right noCenter⟩
  · refine ⟨0, fun u v used _ => ?_⟩
    have h := usedCommon u v used
    simp [Finset.not_nonempty_iff_eq_empty.mp nonempty] at h

def pointGuard (p : Fin 13) (lineWire : ℕ) : Gate := ⟨GateOp.and, [p.val, lineWire]⟩

theorem replaceGuardByEssentialPoint (C : Circuit) (ao : IsAO2 26 C)
    (computes : ComputesIncidence singerLines3 C) {j : ℕ} (valid : j < C.gates.length)
    (op : (gateAt C j).op = GateOp.and) (guard : Fin 2)
    (zero : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (opnd C j guard) 0 = 0)
    (needed : ∃ p l : Fin 13, p ∈ singerLines3 l ∧ offValue C (26+j) {p} {l} = false)
    (few : (essentialPoints C j).card ≤ 1) :
    ∃ p : Fin 13, (∀ X Y : PlaneSet, C.eval (incidenceInput X Y) =
      (replaceGate C j (pointGuard p (opnd C j (1-guard)))).eval (incidenceInput X Y)) ∧
    (replaceGate C j (pointGuard p (opnd C j (1-guard)))).lineDeg 26 (Finset.Ico 13 26) ≤
      C.lineDeg 26 (Finset.Ico 13 26) := by
  obtain ⟨p, l, incident, off⟩ := needed
  let lineWire := opnd C j (1-guard)
  have pNeeded := (memEssentialPoints C j p).mpr ⟨l, incident, off⟩
  have on := essentialSignalTrue C computes j p l incident off
  have guardOn := (signalOperands C ao valid op {p} {l}).mp on guard
  have earlierGuard := opndBound ao valid guard
  have pointOnly : wireValue C (opnd C j guard) {p} ∅ = true :=
    (zeroDegreeIgnoresLines C ao {p} {l} ∅ _ (by omega) zero).symm.trans guardOn
  have mono : Monotone2 C := fun g hg => ⟨ao.1 g hg, (ao.2.2 g hg).le⟩
  have earlier : ∀ w ∈ (pointGuard p lineWire).inputs, w < 26+j := by
    intro w mem
    simp only [pointGuard, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · have := p.isLt; omega
    · exact opndBound ao valid (1-guard)
  have signal (X Y : PlaneSet) : gateSignal C (pointGuard p lineWire) X Y = true ↔
      p ∈ X ∧ wireValue C lineWire X Y = true := by
    simp [pointGuard, gateSignal, GateOp.eval, pointInputValue]
  refine ⟨p, replacePreservesIfDominated C mono computes valid _ earlier (Or.inl rfl)
    (by simp [pointGuard]) ?_ ?_, replaceDegreeBound C 26 (Finset.Ico 13 26) valid _ earlier ?_⟩
  · intro X Y h
    obtain ⟨mem, lineOn⟩ := (signal X Y).mp h
    have guardOn : wireValue C (opnd C j guard) X Y = true :=
      wireMonotone C ao (Finset.singleton_subset_iff.mpr mem) (Finset.empty_subset Y) _ pointOnly
    apply (signalOperands C ao valid op X Y).mpr
    intro b
    fin_cases guard <;> fin_cases b <;> first | exact guardOn | exact lineOn
  · intro q m inc required
    have qNeeded := (memEssentialPoints C j q).mpr ⟨m, inc, required⟩
    have eq := Finset.card_le_one.mp few q qNeeded p pNeeded
    subst q
    exact (signal {p} {m}).mpr ⟨Finset.mem_singleton_self _,
      (signalOperands C ao valid op {p} {m}).mp (essentialSignalTrue C computes j p m inc required) (1-guard)⟩
  · let D := C.lineDegrees 26 (Finset.Ico 13 26)
    have pDegree : D.getD p.val 0 = 0 := by
      change (C.lineDegrees 26 (Finset.Ico 13 26)).getD p.val 0 = 0
      rw [degreeOfRawInput C 26 (Finset.Ico 13 26) (by have := p.isLt; omega)]
      apply ite_eq_right
      intro member
      exact (Nat.not_le_of_lt p.isLt) (Finset.mem_Ico.mp member).1
    change (pointGuard p lineWire).lineDegree D ≤ D.getD (26+j) 0
    simp only [pointGuard, Gate.lineDegree, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, pDegree, Nat.zero_add]
    have member : lineWire ∈ C.gates[j].inputs := by
      rw [← gateAt_eq valid]
      exact opndMem ao valid (1-guard)
    exact degreeOfOperand C 26 (Finset.Ico 13 26) valid (opndBound ao valid (1-guard)) member

#print axioms essentialPointsOnGuardedLines
#print axioms demandTouchesCommonPoint
#print axioms atMostOneEssentialPointWithTwoGuardedLines
#print axioms largeGuardedLineStar
#print axioms replaceGuardByEssentialPoint

end PG3GuardedLineSupport

namespace PG3PairCleanLineLower

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.HeptadCover PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_19026_clean PEqualNP.Outside.L_meta_19026_context
open PEqualNP.Outside.L_meta_5869 (opndBound gateAt_mem val gateVal_eq_val andValOperands)
open PG3RawLineContext PG3EnabledPath PG3DemandModel PG3SingletonSupports PG3CountStars PG3StarWitness PG3LocalBirth
open PG3DisjointLineLower PG3ReducedAlias PG3SilentDegree
open PG3GuardedLineSupport

private theorem singletonIncidence : ∀ u : Fin 26,
    (∃ p : Fin 13, List.ofFn (singletonBits u) = incidenceInput {p} (∅ : PlaneSet)) ∨
    (∃ l : Fin 13, List.ofFn (singletonBits u) = incidenceInput (∅ : PlaneSet) {l}) := by decide +kernel

def pairClean (C : Circuit) (j : ℕ) : Prop :=
  ∀ u v : Fin 26, val C (List.ofFn (pairBits u v)) (26+j) = true → wireIncident u v

def cleanWithSmallPointOperands (C : Circuit) (j : ℕ) : Prop :=
  (∀ u ∈ support C (opnd C j 0), ∀ v ∈ support C (opnd C j 1), wireIncident u v) ∧
  ∀ b : Fin 2, (C.lineDegrees 26 (Finset.Ico 13 26)).getD (opnd C j b) 0 = 2 →
    (support C (opnd C j (1-b))).card ≤ 1 ∧ wireValue C (opnd C j b) Finset.univ ∅ = false

def guardsMultipleLines (C : Circuit) (j : ℕ) : Prop :=
  (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 = 2 ∧
  ∃ guard : Fin 2, (C.lineDegrees 26 (Finset.Ico 13 26)).getD (opnd C j guard) 0 = 0 ∧
    2 ≤ (acceptedLineSingletons C (opnd C j (1-guard))).card ∧
    wireValue C (opnd C j (1-guard)) Finset.univ ∅ = false

theorem lowerWithGuardedLineOperands (C : Circuit) (ao : IsAO2 26 C)
    (distinct : ∀ g ∈ C.gates, g.inputs.Nodup) (computes : ComputesIncidence singerLines3 C)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2) (outputValid : C.output < 26+C.gates.length)
    (allDegrees : ∀ j < C.gates.length, (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 ≤ 2)
    (exceptional : ℕ → Bool)
    (ordinary : ∀ j < C.gates.length, (gateAt C j).op = GateOp.and → exceptional j = false →
      pairClean C j ∨ cleanWithSmallPointOperands C j ∨ guardsMultipleLines C j)
    (exceptions : ∀ j < C.gates.length, (gateAt C j).op = GateOp.and → exceptional j = true →
      (rawLineSupport C (opnd C j 0)).Nonempty ∧ (rawLineSupport C (opnd C j 1)).Nonempty ∧
      ∀ b : Fin 2, ∀ u ∈ support C (opnd C j b), ∃ l : Fin 13, u = Fin.natAdd 13 l) : 64 ≤ C.size := by
  classical
  let N := 26+C.gates.length
  let a (w : ℕ) := opnd C (w-26) 0
  let b (w : ℕ) := opnd C (w-26) 1
  let A (w : ℕ) := modelAnd 26 C.gates (w+1)
  let ex (w : ℕ) := exceptional (w-26)
  let common (j : ℕ) := support C (opnd C j 0) ∩ support C (opnd C j 1)
  let coverOnly (w : ℕ) := decide (ex w = true ∧ (common (w-26)).card ≤ 1)
  let D (w : ℕ) := (C.lineDegrees 26 (Finset.Ico 13 26)).getD w 0
  let guarded (w : ℕ) := decide (ex w = false ∧ guardsMultipleLines C (w-26))
  let countedException (w : ℕ) := ex w || guarded w
  let guard (j : ℕ) : Fin 2 := if h : guardsMultipleLines C j then Classical.choose h.2 else 0
  have guardData (w : ℕ) (on : guarded w = true) :
      D (26+(w-26)) = 2 ∧ D (opnd C (w-26) (guard (w-26))) = 0 ∧
      2 ≤ (acceptedLineSingletons C (opnd C (w-26) (1-guard (w-26)))).card ∧
      wireValue C (opnd C (w-26) (1-guard (w-26))) Finset.univ ∅ = false := by
    have h := (show ex w = false ∧ guardsMultipleLines C (w-26) from of_decide_eq_true on).2
    exact ⟨h.1, by simpa only [guard, dite_eq_left h] using Classical.choose_spec h.2⟩
  let keep (j : ℕ) : Finset (Fin 26) :=
    if exceptional j = true ∧ (gateAt C j).op = GateOp.and ∧ (common j).card ≤ 1 then common j else ∅
  let S := leavesWithSingletons C ao keep
  have spec (j : ℕ) (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and) (on : exceptional j = true) :
      D (26+j) = 2 ∧ ∀ side : Fin 2, D (opnd C j side) = 1 := by
    have caseData := exceptions j valid andOp on
    exact degreeTwoFromBothLineSupports C ao valid andOp (allDegrees j valid) caseData.1 caseData.2.1
  have onlyDegreeTwo (j : ℕ) (valid : j < C.gates.length) (small : D (26+j) ≤ 1) : keep j = ∅ := by
    unfold keep
    split
    · rename_i yes
      have h := (spec j valid yes.2.1 yes.1).1
      omega
    · rfl
  have sides (j : ℕ) (valid : j < C.gates.length) (andOp : (gateAt C j).op = GateOp.and)
      (on : exceptional j = true) (side : Fin 2) : S (opnd C j side) = support C (opnd C j side) := by
    have earlier := opndBound ao valid side
    exact sameThroughDegreeOne C ao keep onlyDegreeTwo _ (by omega) ((spec j valid andOp on).2 side).le
  have ops : binaryOps C.gates := fun g hg => ⟨ao.1 g hg, (ao.2.2 g hg).le⟩
  have noConst : ∀ g ∈ C.gates, g.op = GateOp.and → g.inputs ≠ [] := by
    intro g hg _ empty
    have length := ao.2.2 g hg
    simp [empty] at length
  have sound := keepsSingletonTruth C ao distinct keep (by
    intro j valid andOp u member
    have present : u ∈ support C (opnd C j 0) ∧ u ∈ support C (opnd C j 1) := by
      unfold keep at member
      split at member
      · exact Finset.mem_inter.mp member
      · exact (Finset.notMem_empty u member).elim
    have both := andValOperands ao valid andOp (singletonBits u)
    rw [gateVal_eq_val] at both
    apply both.mpr
    intro side
    have earlier := opndBound ao valid side
    have inLeaf : u ∈ leaves 26 C.gates (opnd C j side+1) := by
      fin_cases side
      · exact present.1
      · exact present.2
    exact leaves_accept C.gates ops noConst _ (by omega) u inLeaf)
  have rootEmpty : S C.output = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro u member
    have active := sound C.output outputValid u member
    rcases singletonIncidence u with ⟨p, input⟩ | ⟨l, input⟩
    · rw [input] at active
      change C.eval (incidenceInput {p} (∅ : PlaneSet)) = true at active
      rw [computes] at active
      simp [incidenceFun] at active
    · rw [input] at active
      change C.eval (incidenceInput (∅ : PlaneSet) {l}) = true at active
      rw [computes] at active
      simp [incidenceFun] at active
  have index (w : ℕ) (lo : 26 ≤ w) : 26+(w-26) = w := by omega
  have valid (w : ℕ) (hi : w < N) (lo : 26 ≤ w) : w-26 < C.gates.length := by dsimp [N] at hi; omega
  have kind (w : ℕ) (lo : 26 ≤ w) (hi : w < N) : A w = true ↔ (gateAt C (w-26)).op = GateOp.and := by
    have idx : w+1 = 27+(w-26) := by omega
    simpa only [A, idx] using modelAndIff C ao distinct (valid w hi lo)
  have supportEq (w : ℕ) (lo : 26 ≤ w) (hi : w < N) : S w = if A w then keep (w-26) else S (a w) ∪ S (b w) := by
    have sx := supportAtGate C ao keep (valid w hi lo)
    have idx : 27+(w-26) = w+1 := by omega
    simpa only [index w lo, idx, S, A, a, b] using sx
  have orGate (w : ℕ) (lo : 26 ≤ w) (hi : w < N) (op : A w = false) : (gateAt C (w-26)).op = GateOp.or := by
    apply (ao.1 _ (gateAt_mem (valid w hi lo))).resolve_left
    intro andOp
    exact Bool.false_ne_true (op.symm.trans ((kind w lo hi).mpr andOp))
  let ctx (j : ℕ) : PlaneSet → Bool := if h : D (26+j) = 2 then
    Classical.choose (pointOverrideDecomposition C ao h bound) else fun _ => false
  have override (j : ℕ) (degree : D (26+j) = 2) (X Y : PlaneSet) (z : Bool) :
      (overrideWires (26+j) z (incidenceInput X Y) C.gates).getD C.output false =
        (offValue C (26+j) X Y || (z && ctx j X)) := by
    simpa only [ctx, dite_eq_left degree] using Classical.choose_spec (pointOverrideDecomposition C ao degree bound) X Y z
  let guardedPoints (w : ℕ) := commonPoints (acceptedLineSingletons C (opnd C (w-26) (1-guard (w-26))))
  let extra (w : ℕ) : Finset (Fin 26) := if guarded w then (guardedPoints w).image (Fin.castAdd 13) else
    (Finset.univ.filter fun p : Fin 13 => ctx (w-26) {p} = true).image (Fin.castAdd 13)
  have guardSmall (w : ℕ) (on : guarded w = true) : (extra w).card ≤ 1 := by
    simp only [extra, on, ite_true]
    exact Finset.card_image_le.trans (commonPointsAtMostOne _ (guardData w on).2.2.1)
  have rangeCount : ((Finset.range N).filter (fun w => 26 ≤ w)).card ≤ C.size := by
    have eq : (Finset.range N).filter (fun w => 26 ≤ w) = Finset.Ico 26 N := by ext w; simp [and_comm]
    rw [eq, Nat.card_Ico]
    simp [N, Circuit.size]
  have rootH (u v : Fin 26) (h : planeGraph.Adj u v) : demand C C.output u v :=
    rootDemand C computes ((planeGraphIncidence u v).mp h)
  have inputH (w : ℕ) (u v : Fin 26) (lo : w < 26) (used : demand C w u v) : u ∈ S w ∨ v ∈ S w := by
    change u ∈ leavesWithSingletons C ao keep w ∨ v ∈ leavesWithSingletons C ao keep w
    rw [supportAtInput C ao keep lo]
    simpa only [support, leaves_input _ _ _ lo] using demandAtInput C lo used
  have earlierA (w : ℕ) (lo : 26 ≤ w) (hi : w < N) : a w < w :=
    (opndBound ao (valid w hi lo) 0).trans_le (index w lo).le
  have earlierB (w : ℕ) (lo : 26 ≤ w) (hi : w < N) : b w < w :=
    (opndBound ao (valid w hi lo) 1).trans_le (index w lo).le
  have orSupport (w : ℕ) (lo : 26 ≤ w) (hi : w < N) (op : A w = false) : S w = S (a w) ∪ S (b w) := by
    rw [supportEq w lo hi, op]
    rfl
  have orH (w : ℕ) (u v : Fin 26) (lo : 26 ≤ w) (hi : w < N) (op : A w = false) (used : demand C w u v) :
      demand C (a w) u v ∨ demand C (b w) u v :=
    demandAtOr C ao (valid w hi lo) (orGate w lo hi op) (by rwa [index w lo])
  have andH (w : ℕ) (u v : Fin 26) (lo : 26 ≤ w) (hi : w < N) (op : A w = true) (used : demand C w u v) :
      demand C (a w) u v ∧ demand C (b w) u v := by
    have here : demand C (26+(w-26)) u v := by rwa [index w lo]
    exact ⟨demandAtAnd C ao (valid w hi lo) ((kind w lo hi).mp op) here 0,
      demandAtAnd C ao (valid w hi lo) ((kind w lo hi).mp op) here 1⟩
  have noBirthOnCover (w : ℕ) (u v : Fin 26) (lo : 26 ≤ w) (hi : w < N) (op : A w = true)
      (coverGate : coverOnly w = true) (used : demand C w u v) (noU : u ∉ S w) (noV : v ∉ S w)
      (left : u ∈ S (a w) ∨ v ∈ S (a w)) (right : u ∈ S (b w) ∨ v ∈ S (b w)) : False := by
      have data : ex w = true ∧ (common (w-26)).card ≤ 1 := of_decide_eq_true coverGate
      have exGate := data.1
      have andOp := (kind w lo hi).mp op
      change u ∈ S (opnd C (w-26) 0) ∨ v ∈ S (opnd C (w-26) 0) at left
      change u ∈ S (opnd C (w-26) 1) ∨ v ∈ S (opnd C (w-26) 1) at right
      rw [sides _ (valid w hi lo) andOp exGate 0] at left
      rw [sides _ (valid w hi lo) andOp exGate 1] at right
      have pure := (exceptions (w-26) (valid w hi lo) andOp exGate).2.2
      obtain ⟨p, l, _, orient, _, _⟩ := used
      have noPoint (side : Fin 2) : Fin.castAdd 13 p ∉ support C (opnd C (w-26) side) := by
        intro h
        obtain ⟨m, eq⟩ := pure side _ h
        have vals := congrArg Fin.val eq
        simp at vals
        have := p.isLt
        omega
      have kept (left : Fin.natAdd 13 l ∈ support C (opnd C (w-26) 0))
          (right : Fin.natAdd 13 l ∈ support C (opnd C (w-26) 1)) : Fin.natAdd 13 l ∈ S w := by
        rw [supportEq w lo hi, op]
        change Fin.natAdd 13 l ∈ keep (w-26)
        have yes : exceptional (w-26) = true ∧ (gateAt C (w-26)).op = GateOp.and ∧ (common (w-26)).card ≤ 1 :=
          ⟨exGate, andOp, data.2⟩
        rw [show keep (w-26) = common (w-26) from ite_eq_left yes]
        exact Finset.mem_inter.mpr ⟨left, right⟩
      rcases orient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact noV (kept (left.resolve_left (noPoint 0)) (right.resolve_left (noPoint 1)))
      · exact noU (kept (left.resolve_right (noPoint 0)) (right.resolve_right (noPoint 1)))
  have outputDecompose (j : ℕ) (degree : D (26+j) = 2) (X Y : PlaneSet) : C.eval (incidenceInput X Y) =
      (offValue C (26+j) X Y || (wireValue C (26+j) X Y && ctx j X)) := by
    have h := override j degree X Y (wireValue C (26+j) X Y)
    unfold PG3RawLineContext.wireValue at h
    rwa [overrideWithOriginalValue] at h
  have onePoint (w : ℕ) (lo : 26 ≤ w) (hi : w < N) (op : A w = true)
      (exGate : ex w = true) (edgeGate : coverOnly w = false) :
      (Finset.univ.filter (fun p : Fin 13 => ctx (w-26) {p} = true)).card ≤ 1 := by
    have andOp := (kind w lo hi).mp op
    have pure := (exceptions (w-26) (valid w hi lo) andOp exGate).2.2
    have large : 2 ≤ (common (w-26)).card := by
      by_contra! small
      have paid : coverOnly w = true := decide_eq_true ⟨exGate, by omega⟩
      exact Bool.false_ne_true (edgeGate.symm.trans paid)
    have raw := sharedRawLineCard C ao distinct ((earlierA w lo hi).trans hi) ((earlierB w lo hi).trans hi) (pure 0)
    exact onePointSingletonForSharedLines C ao computes (valid w hi lo) andOp (large.trans raw) (ctx (w-26))
      (outputDecompose (w-26) (spec (w-26) (valid w hi lo) andOp exGate).1)
  have regularPlan (w : ℕ) (lo : 26 ≤ w) (hi : w < N) (op : A w = true) (regular : ex w = false)
      (notGuarded : guarded w = false) :
      ((S (a w)).card ≤ 1 ∨ (S (b w)).card ≤ 1) ∧
      ∃ c : Fin 26, ∃ side : Fin 2, ∀ u v, demand C w u v →
        (u ∈ S (a w) ∨ v ∈ S (a w)) → (u ∈ S (b w) ∨ v ∈ S (b w)) →
        starOnLeaves (S (opnd C (w-26) side)) c u v := by
    let j := w-26
    have hj := valid w hi lo
    have andOp := (kind w lo hi).mp op
    have earlier (b : Fin 2) : opnd C j b < N := ((opndBound ao hj b).trans_le (index w lo).le).trans hi
    have crossPlan (cross : ∀ u ∈ S (a w), ∀ v ∈ S (b w), wireIncident u v) :
        ((S (a w)).card ≤ 1 ∨ (S (b w)).card ≤ 1) ∧
        ∃ c : Fin 26, ∃ side : Fin 2, ∀ u v, demand C w u v →
          (u ∈ S (a w) ∨ v ∈ S (a w)) → (u ∈ S (b w) ∨ v ∈ S (b w)) →
          starOnLeaves (S (opnd C j side)) c u v := by
      constructor
      · by_contra! large
        obtain ⟨u, hu, v, hv, ne⟩ := Finset.one_lt_card.mp large.1
        obtain ⟨p, hp, q, hq, diff⟩ := Finset.one_lt_card.mp large.2
        have join (u v : Fin 26) (hu : u ∈ S (a w)) (hv : v ∈ S (b w)) : planeGraph.Adj u v :=
          (planeGraphIncidence _ _).mpr (cross u hu v hv)
        exact planeGraphNoRectangle u p v q ne diff ⟨join u p hu hp, (join v p hv hp).symm, join v q hv hq, (join u q hu hq).symm⟩
      · obtain ⟨c, side, stars⟩ := cleanStarOnSupports (fun side => S (opnd C j side)) cross
        exact ⟨c, side, fun u v _ => stars u v⟩
    have clean : pairClean C j ∨ cleanWithSmallPointOperands C j := by
      rcases ordinary j hj andOp regular with cleanPairs | cleanLeaves | mask
      · exact Or.inl cleanPairs
      · exact Or.inr cleanLeaves
      · exact (Bool.false_ne_true (notGuarded.symm.trans (decide_eq_true ⟨regular,mask⟩))).elim
    rcases clean with cleanPairs | cleanLeaves
    · exact crossPlan (pairCleanOnEnlargedLeaves C ao keep hj andOp sound cleanPairs)
    by_cases bothLow : ∀ side : Fin 2, D (opnd C j side) ≤ 1
    · apply crossPlan
      intro u hu v hv
      have unchanged (b : Fin 2) : S (opnd C j b) = support C (opnd C j b) :=
        sameThroughDegreeOne C ao keep onlyDegreeTwo _ (earlier b) (bothLow b)
      exact cleanLeaves.1 u (unchanged 0 ▸ hu) v (unchanged 1 ▸ hv)
    · obtain ⟨lineSide, high⟩ := not_forall.mp bothLow
      have sum : D (26+j) = D (opnd C j 0) + D (opnd C j 1) := degreeOfAnd C ao hj andOp
      have limit : D (26+j) ≤ 2 := allDegrees j hj
      have degrees : D (26+j) = 2 ∧ D (opnd C j lineSide) = 2 ∧ D (opnd C j (1-lineSide)) = 0 := by
        fin_cases lineSide
        · change ¬ D (opnd C j 0) ≤ 1 at high
          change D (26+j) = 2 ∧ D (opnd C j 0) = 2 ∧ D (opnd C j 1) = 0
          omega
        · change ¬ D (opnd C j 1) ≤ 1 at high
          change D (26+j) = 2 ∧ D (opnd C j 1) = 2 ∧ D (opnd C j 0) = 0
          omega
      have mask := cleanLeaves.2 lineSide degrees.2.1
      have small : (S (opnd C j (1-lineSide))).card ≤ 1 := by
        have smallDegree : D (opnd C j (1-lineSide)) ≤ 1 := by rw [degrees.2.2]; decide
        have same : S (opnd C j (1-lineSide)) = support C (opnd C j (1-lineSide)) :=
          sameThroughDegreeOne C ao keep onlyDegreeTwo (opnd C j (1-lineSide)) (earlier (1-lineSide)) smallDegree
        rw [same]
        exact mask.1
      have smallSide : (S (a w)).card ≤ 1 ∨ (S (b w)).card ≤ 1 := by
        fin_cases lineSide
        · exact Or.inr small
        · exact Or.inl small
      refine ⟨smallSide, ?_⟩
      by_cases notEmpty : (S (opnd C j (1-lineSide))).Nonempty
      · obtain ⟨point, mem⟩ := notEmpty
        obtain ⟨p, rfl⟩ := zeroDegreeLeavesArePoints C ao distinct keep onlyDegreeTwo (earlier _) degrees.2.2 point mem
        have eq : S (opnd C j (1-lineSide)) = {Fin.castAdd 13 p} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr mem) (by simpa using small)).symm
        have mono : Monotone2 C := fun g hg => ⟨ao.1 g hg, (ao.2.2 g hg).le⟩
        have justLines := leavesAreLinesWhenFalseOnPoints C mono S sound (earlier lineSide) mask.2
        have toggle : (1 - (1 - lineSide) : Fin 2) = lineSide := by fin_cases lineSide <;> decide
        have pure : ∀ u ∈ S (opnd C j (1 - (1-lineSide))), ∃ l : Fin 13, u = Fin.natAdd 13 l := by
          simpa only [toggle] using justLines
        refine ⟨Fin.castAdd 13 p, lineSide, fun u v used left right => ?_⟩
        have pointTouch : u ∈ S (opnd C j (1-lineSide)) ∨ v ∈ S (opnd C j (1-lineSide)) := by
          fin_cases lineSide <;> first | exact left | exact right
        have lineTouch : u ∈ S (opnd C j (1 - (1-lineSide))) ∨ v ∈ S (opnd C j (1 - (1-lineSide))) := by
          rw [toggle]
          fin_cases lineSide <;> first | exact left | exact right
        have star := singlePointOperandStar C ao computes S hj andOp degrees.1 bound (1-lineSide) p eq pure sound
          (ctx j) (override j degrees.1) u v (by simpa only [j, index w lo] using used) pointTouch lineTouch
        simpa only [toggle] using star
      · refine ⟨0, 0, fun u v _ left right => ?_⟩
        have pointTouch : u ∈ S (opnd C j (1-lineSide)) ∨ v ∈ S (opnd C j (1-lineSide)) := by
          fin_cases lineSide <;> first | exact left | exact right
        exact (notEmpty (pointTouch.elim (fun h => ⟨u, h⟩) (fun h => ⟨v, h⟩))).elim
  have chooseStar : ∀ w, ∃ center : Fin 26, ∃ side : Fin 2,
      26 ≤ w → w < N → A w = true → coverOnly w = false → ∀ u v,
      demand C w u v → (u ∈ S (a w) ∨ v ∈ S (a w)) → (u ∈ S (b w) ∨ v ∈ S (b w)) →
      starOnLeaves (S (opnd C (w-26) side)) center u v := by
    intro w
    by_cases ready : 26 ≤ w ∧ w < N ∧ A w = true ∧ coverOnly w = false
    · obtain ⟨lo, hi, op, edgeGate⟩ := ready
      cases exGate : ex w with
      | false =>
        cases isGuarded : guarded w with
        | false =>
          obtain ⟨center, side, h⟩ := (regularPlan w lo hi op exGate isGuarded).2
          exact ⟨center, side, fun _ _ _ _ => h⟩
        | true =>
          let j := w-26
          let g := guard j
          let source := opnd C j (1-g)
          have data := guardData w isGuarded
          have available : source < N :=
            ((opndBound ao (valid w hi lo) (1-g)).trans_le (index w lo).le).trans hi
          have mono : Monotone2 C := fun gate member => ⟨ao.1 gate member, (ao.2.2 gate member).le⟩
          obtain ⟨center, stars⟩ := largeGuardedLineStar C ao computes (valid w hi lo) ((kind w lo hi).mp op)
            data.1 bound g data.2.1 data.2.2.1 (S source)
            (leavesAreLinesWhenFalseOnPoints C mono S sound available data.2.2.2) (sound source available)
          refine ⟨center, 1-g, fun _ _ _ _ u v used left right => stars u v (by rwa [index w lo]) ?_⟩
          have sideCases : ∀ s : Fin 2, s = 0 ∨ s = 1 := by decide
          change u ∈ S (opnd C j (1-g)) ∨ v ∈ S (opnd C j (1-g))
          rcases sideCases g with eq | eq
          · rw [eq]; exact right
          · rw [eq]; exact left
      | true =>
        have andOp := (kind w lo hi).mp op
        have pure := (exceptions (w-26) (valid w hi lo) andOp exGate).2.2
        have degree := (spec (w-26) (valid w hi lo) andOp exGate).1
        obtain ⟨c, side, h⟩ := sharedLineStarWitness C ao distinct computes (valid w hi lo) andOp degree bound pure
          (ctx (w-26)) (override (w-26) degree) (onePoint w lo hi op exGate edgeGate)
        have same := sides (w-26) (valid w hi lo) andOp exGate
        refine ⟨c, side, fun _ _ _ _ u v used left right => ?_⟩
        change (u ∈ S (opnd C (w-26) 0) ∨ v ∈ S (opnd C (w-26) 0)) at left
        change (u ∈ S (opnd C (w-26) 1) ∨ v ∈ S (opnd C (w-26) 1)) at right
        rw [same 0] at left
        rw [same 1] at right
        rw [same side]
        exact h u v (by rwa [index w lo]) left right
    · exact ⟨0, 0, fun lo hi op edgeGate => (ready ⟨lo, hi, op, edgeGate⟩).elim⟩
  choose center side star using chooseStar
  let source (w : ℕ) := opnd C (w-26) (side w)
  have starCover (u v : Fin 26) (e : planeGraph.Adj u v) : ∃ w, 26 ≤ w ∧ w < N ∧ A w = true ∧
      coverOnly w = false ∧ source w < N ∧ starOnLeaves (S (source w)) (center w) u v := by
    obtain ⟨w,lo,hi,op,used,noU,noV,left,right⟩ := birthAtTwoInputs 26 26 N C.output S (demand C) a b A u v
      outputValid (rootH u v e) (by simp [rootEmpty]) (by simp [rootEmpty]) inputH earlierA earlierB orSupport orH andH
    have paid : coverOnly w = false := Bool.eq_false_of_not_eq_true (fun h =>
      noBirthOnCover w u v lo hi op h used noU noV left right)
    have earlier := opndBound ao (valid w hi lo) (side w)
    exact ⟨w, lo, hi, op, paid, (earlier.trans_le (index w lo).le).trans hi, star w lo hi op paid u v used left right⟩
  have counted : ∃ T : Finset (Fin 26), (∀ u v, planeGraph.Adj u v → u ∈ T ∨ v ∈ T) ∧
      planeGraph.edgeFinset.card + T.card ≤ C.size+1 := by
    refine countWithAssignedStars 26 26 N C.output C.size planeGraph S extra (demand C) a b A countedException coverOnly center source
      planeGraphNoRectangle outputValid rootEmpty rootH
      (fun w lo => by
        change (leavesWithSingletons C ao keep w).card ≤ 1
        rw [supportAtInput C ao keep lo]
        simp)
      inputH earlierA earlierB orSupport orH andH ?_ ?_ ?_ starCover ?_ ?_
      Fin.val Fin.isLt (fun u => supportAtInput C ao keep u.isLt) rangeCount
    · intro w lo hi op
      rw [supportEq w lo hi, op]
      change (keep (w-26)).card ≤ 1
      unfold keep
      split
      · rename_i yes
        exact yes.2.2
      · simp
    · intro w lo hi op ordinaryGate
      obtain ⟨regular, notGuarded⟩ := Bool.or_eq_false_iff.mp ordinaryGate
      exact (regularPlan w lo hi op regular notGuarded).1
    · intro w lo hi op edgeGate exception
      cases on : guarded w with
      | true => exact guardSmall w on
      | false =>
        have exGate : ex w = true := by simpa [countedException, on] using exception
        simp only [extra, on]
        exact Finset.card_image_le.trans (onePoint w lo hi op exGate edgeGate)
    · intro w u v lo hi op exception _ _ used
      by_cases on : guarded w = true
      · have data := guardData w on
        simp only [extra, on, ite_true]
        exact demandTouchesCommonPoint C ao computes (valid w hi lo) ((kind w lo hi).mp op)
          data.1 bound (guard (w-26)) data.2.1 (by rwa [index w lo])
      have notGuarded := Bool.eq_false_of_not_eq_true on
      have exGate : ex w = true := by simpa [countedException, notGuarded] using exception
      simp only [extra, notGuarded]
      have degree := (spec (w-26) (valid w hi lo) ((kind w lo hi).mp op) exGate).1
      obtain ⟨p, l, _, orient, path, _⟩ := used
      have active := enabledDegreeTwoContext C ao computes (valid w hi lo) degree bound (ctx (w-26))
        (override (w-26) degree) {p} {l} (by rwa [index w lo])
      have mem : Fin.castAdd 13 p ∈ ((Finset.univ.filter fun q : Fin 13 => ctx (w-26) {q} = true).image (Fin.castAdd 13)) :=
        Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, active⟩, rfl⟩
      rcases orient with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl mem
      · exact Or.inr mem
    · intro w lo hi op exception left right
      by_cases on : guarded w = true
      · exact (guardSmall w on).trans (by decide)
      have notGuarded := Bool.eq_false_of_not_eq_true on
      have exGate : ex w = true := by simpa [countedException, notGuarded] using exception
      simp only [extra, notGuarded]
      have valid := valid w hi lo
      have andOp := (kind w lo hi).mp op
      have pure := (exceptions (w-26) valid andOp exGate).2.2
      have degree := (spec (w-26) valid andOp exGate).1
      have range (side : Fin 2) : (S (opnd C (w-26) side)).card ≤ (rawLineSupport C (opnd C (w-26) side)).card := by
        have earlier := opndBound ao valid side
        rw [sides (w-26) valid andOp exGate side]
        exact rawLineSupportCard C ao distinct ((earlier.trans_le (index w lo).le).trans hi) (pure side)
      have decompose (X Y : PlaneSet) : C.eval (incidenceInput X Y) =
          (offValue C (26+(w-26)) X Y || (wireValue C (26+(w-26)) X Y && ctx (w-26) X)) := by
        have h := override (w-26) degree X Y (wireValue C (26+(w-26)) X Y)
        unfold PG3RawLineContext.wireValue at h
        rwa [overrideWithOriginalValue] at h
      exact Finset.card_image_le.trans (twoPointSingletonsForContext C ao computes valid andOp
        (left.trans_le (range 0)) (right.trans_le (range 1)) (ctx (w-26)) decompose)
  obtain ⟨T, cover, cost⟩ := counted
  rw [planeGraphEdges] at cost
  have minimum := planeGraphCover T cover
  omega

theorem lowerWithCleanGatesAndSmallPointOperands (C : Circuit) (ao : IsAO2 26 C)
    (distinct : ∀ g ∈ C.gates, g.inputs.Nodup) (computes : ComputesIncidence singerLines3 C)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2) (outputValid : C.output < 26+C.gates.length)
    (allDegrees : ∀ j < C.gates.length, (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 ≤ 2)
    (exceptional : ℕ → Bool)
    (ordinary : ∀ j < C.gates.length, (gateAt C j).op = GateOp.and → exceptional j = false →
      pairClean C j ∨ cleanWithSmallPointOperands C j)
    (exceptions : ∀ j < C.gates.length, (gateAt C j).op = GateOp.and → exceptional j = true →
      (rawLineSupport C (opnd C j 0)).Nonempty ∧ (rawLineSupport C (opnd C j 1)).Nonempty ∧
      ∀ b : Fin 2, ∀ u ∈ support C (opnd C j b), ∃ l : Fin 13, u = Fin.natAdd 13 l) : 64 ≤ C.size :=
  lowerWithGuardedLineOperands C ao distinct computes bound outputValid allDegrees exceptional
    (fun j valid op regular => (ordinary j valid op regular).elim Or.inl fun h => Or.inr (Or.inl h)) exceptions

theorem lowerWithAnySharedLinesInExceptions (C : Circuit) (ao : IsAO2 26 C)
    (distinct : ∀ g ∈ C.gates, g.inputs.Nodup) (computes : ComputesIncidence singerLines3 C)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2) (outputValid : C.output < 26+C.gates.length)
    (allDegrees : ∀ j < C.gates.length, (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 ≤ 2)
    (exceptional : ℕ → Bool)
    (ordinary : ∀ j < C.gates.length, (gateAt C j).op = GateOp.and → exceptional j = false → pairClean C j)
    (exceptions : ∀ j < C.gates.length, (gateAt C j).op = GateOp.and → exceptional j = true →
      (rawLineSupport C (opnd C j 0)).Nonempty ∧ (rawLineSupport C (opnd C j 1)).Nonempty ∧
      ∀ b : Fin 2, ∀ u ∈ support C (opnd C j b), ∃ l : Fin 13, u = Fin.natAdd 13 l) : 64 ≤ C.size :=
  lowerWithCleanGatesAndSmallPointOperands C ao distinct computes bound outputValid allDegrees exceptional
    (fun j hj op ex => Or.inl (ordinary j hj op ex)) exceptions

theorem lowerWithOneSharedLinePerExceptionalGate (C : Circuit) (ao : IsAO2 26 C)
    (distinct : ∀ g ∈ C.gates, g.inputs.Nodup) (computes : ComputesIncidence singerLines3 C)
    (bound : HasLineDegree 26 (Finset.Ico 13 26) C 2) (outputValid : C.output < 26+C.gates.length)
    (allDegrees : ∀ j < C.gates.length, (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 ≤ 2)
    (exceptional : ℕ → Bool)
    (ordinary : ∀ j < C.gates.length, (gateAt C j).op = GateOp.and → exceptional j = false →
      ∀ u v : Fin 26, val C (List.ofFn (pairBits u v)) (26+j) = true → wireIncident u v)
    (exceptions : ∀ j < C.gates.length, (gateAt C j).op = GateOp.and → exceptional j = true →
      (rawLineSupport C (opnd C j 0)).Nonempty ∧ (rawLineSupport C (opnd C j 1)).Nonempty ∧
      (support C (opnd C j 0) ∩ support C (opnd C j 1)).card ≤ 1 ∧
      ∀ b : Fin 2, ∀ u ∈ support C (opnd C j b), ∃ l : Fin 13, u = Fin.natAdd 13 l) : 64 ≤ C.size :=
  lowerWithAnySharedLinesInExceptions C ao distinct computes bound outputValid allDegrees exceptional ordinary (fun j hj op ex =>
    let data := exceptions j hj op ex
    ⟨data.1, data.2.1, data.2.2.2⟩)

def lineOnlyOperands (C : Circuit) (j : ℕ) : Prop :=
  (rawLineSupport C (opnd C j 0)).Nonempty ∧ (rawLineSupport C (opnd C j 1)).Nonempty ∧
  ∀ b : Fin 2, ∀ u ∈ support C (opnd C j b), ∃ l : Fin 13, u = Fin.natAdd 13 l

def countedOrdinaryAnd (C : Circuit) (j : ℕ) : Prop :=
  pairClean C j ∨ guardsMultipleLines C j ∨ (incidentLeaves C j ∧ ∀ b : Fin 2,
    (C.lineDegrees 26 (Finset.Ico 13 26)).getD (opnd C j b) 0 = 2 → (support C (opnd C j (1-b))).card ≤ 1)

def hasOtherAnd (C : Circuit) : Prop :=
  ∃ j < C.gates.length, (gateAt C j).op = GateOp.and ∧
    ¬ countedOrdinaryAnd C j ∧ ¬ lineOnlyOperands C j

theorem lowerFromOtherAnd
    (exception : ∀ C : Circuit, IsAO2 26 C → (∀ g ∈ C.gates, g.inputs.Nodup) →
      ComputesIncidence singerLines3 C → C.lineDeg 26 (Finset.Ico 13 26) = 2 →
      C.output + 1 = 26 + C.size → C.size ≤ 63 →
      (∀ j < C.gates.length, ∃ p l : Fin 13, p ∈ singerLines3 l ∧ offValue C (26+j) {p} {l} = false) →
      (∀ j < C.gates.length, (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+j) 0 ≤ 2) →
      hasOtherAnd C → False) :
    ∀ C : Circuit, Monotone2 C → ComputesIncidence singerLines3 C →
      HasLineDegree 26 (Finset.Ico 13 26) C 2 → 64 ≤ C.size := by
  classical
  apply lowerFromRestrictedDirty
  intro C ao distinct computes degree rooted small _ essential degrees _ pointOnlyFalse _ _ _
  by_cases bad : hasOtherAnd C
  · exact exception C ao distinct computes degree rooted small essential degrees bad
  · let exceptional (j : ℕ) := decide (¬ countedOrdinaryAnd C j)
    have outputValid : C.output < 26+C.gates.length := by
      change C.output < 26+C.size
      omega
    have lower := lowerWithGuardedLineOperands C ao distinct computes degree.le outputValid degrees exceptional
      (fun j valid op regular => by
        have yes : countedOrdinaryAnd C j := Classical.byContradiction (decide_eq_false_iff_not.mp regular)
        rcases yes with pair | mask | ⟨leaf, smallMask⟩
        · exact Or.inl pair
        · exact Or.inr (Or.inr mask)
        · refine Or.inr (Or.inl ⟨leaf, ?_⟩)
          intro b high
          refine ⟨smallMask b high, ?_⟩
          let w := opnd C j b
          have earlier := opndBound ao valid b
          change w < 26+j at earlier
          have gate : 26 ≤ w := by
            by_contra! raw
            change (C.lineDegrees 26 (Finset.Ico 13 26)).getD w 0 = 2 at high
            rw [degreeOfRawInput C 26 (Finset.Ico 13 26) raw] at high
            split at high <;> omega
          let k := w-26
          have idx : 26+k = w := by dsimp [k]; omega
          have before : k < C.gates.length := by dsimp [k]; omega
          have earlierHigh : (C.lineDegrees 26 (Finset.Ico 13 26)).getD (26+k) 0 = 2 := by
            rw [idx]; exact high
          have off := pointOnlyFalse k before earlierHigh
          rw [idx] at off
          exact off)
      (fun j valid op ex => by
        have notClean : ¬ countedOrdinaryAnd C j := of_decide_eq_true ex
        by_contra notLine
        exact bad ⟨j, valid, op, notClean, notLine⟩)
    omega

#print axioms lowerWithGuardedLineOperands
#print axioms lowerWithCleanGatesAndSmallPointOperands
#print axioms lowerWithAnySharedLinesInExceptions
#print axioms lowerWithOneSharedLinePerExceptionalGate
#print axioms lowerFromOtherAnd

end PG3PairCleanLineLower

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124177__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev B := BitVec 320
abbrev Sig := B × B
def top : B := BitVec.allOnes 320
def zero : Sig := (0,0)
def one : Sig := (top,top)
def target : Sig := (top,0)
def neg (a : Sig) : Sig := (~~~a.1,~~~a.2)
def bin (isOr : Bool) (a b : Sig) : Sig :=
  if isOr then (a.1 ||| b.1,a.2 ||| b.2) else (a.1 &&& b.1,a.2 &&& b.2)
def sep (d : Bool) (a : Sig) : B :=
  if d then a.1 ^^^ a.2 else a.1 &&& ~~~a.2
def unionSep (d : Bool) : List Sig → B
  | [] => 0
  | a::l => sep d a ||| unionSep d l

def dropped (del v : List Sig) : List Sig := v.filter (fun x => !(del.contains x))

abbrev Cov := B × B × B

def addCov (z : B) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))

def coverage (d : Bool) (v : List Sig) : Cov :=
  v.foldr (fun a c => addCov (sep d a) c) (0,0,0)

def takeOne (c : Cov) (a : B) : B := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : B) : B :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))

private theorem cov_one (c : Cov) (a : B) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl

private theorem cov_two (c : Cov) (a b : B) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem add_swap (c : Cov) (a b : B) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem cov_perm (d : Bool) {l r : List Sig} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (sep d a)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem cov_union (d : Bool) (v : List Sig) : (coverage d v).1=unionSep d v := by
  induction v with
  | nil => rfl
  | cons a v ih => change sep d a ||| (coverage d v).1 = (sep d a ||| unionSep d v); rw [ih]

private lemma bin_comm (d : Bool) (a b : Sig) : bin d a b = bin d b a := by
  cases d <;> simp [bin,BitVec.and_comm,BitVec.or_comm]

def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one

def Live : Nat → Nat → Finset Sig → Prop
  | 0, t, S => t = 0 ∧ S = {target}
  | k+1, t, S =>
    (∃ u U a, t = u+1 ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧ Live k u (insert (neg a) U)) ∨
    (∃ U a b d, S = insert a (insert b U) ∧ proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live k t (insert (bin d a b) U))

lemma Live.stop : Live 0 0 {target} := ⟨rfl,rfl⟩

lemma Live.unary {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : Live k t (insert (neg a) U)) :
      Live (k+1) (t+1) (insert a U) := Or.inl ⟨_,_,_,rfl,rfl,ha,hfresh,tail⟩

lemma Live.binary {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live k t (insert (bin d a b) U)) :
      Live (k+1) t (insert a (insert b U)) := Or.inr ⟨_,_,_,_,rfl,ha,hb,hab,hfresh,tail⟩

lemma liveInd {P : ∀ k t S, Live k t S → Prop}
    (stop : P 0 0 {target} Live.stop)
    (unary : ∀ {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : Live k t (insert (neg a) U)), P k t (insert (neg a) U) tail → P (k+1) (t+1) (insert a U) (Live.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live k t (insert (bin d a b) U)), P k t (insert (bin d a b) U) tail → P (k+1) t (insert a (insert b U)) (Live.binary ha hb hab hfresh tail))
    {k t S} (h : Live k t S) : P k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    exact stop
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

lemma liveCases {P : ∀ k t S, Live k t S → Prop}
    (stop : P 0 0 {target} Live.stop)
    (unary : ∀ {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : Live k t (insert (neg a) U)), P (k+1) (t+1) (insert a U) (Live.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live k t (insert (bin d a b) U)), P (k+1) t (insert a (insert b U)) (Live.binary ha hb hab hfresh tail))
    {k t S} (h : Live k t S) : P k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    exact stop
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail
    · exact binary ha hb hab hf tail

private lemma target_proper : proper target := by unfold proper target zero one top; decide
private lemma live_proper {k t S} (h : Live k t S) : ∀ a ∈ S, proper a := by
  induction h using liveInd with
  | stop => simpa using target_proper
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {k t S} (h : Live k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using liveInd with
  | stop => simp
  | @unary k t U a ha hf _ ih =>
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

private lemma sep_unary (t : Nat) (a : Sig) (i : Nat)
    (h : (sep (decide (0<t)) (neg a)).getLsbD i = true) :
    (sep true a).getLsbD i = true := by
  by_cases hi : i < 320
  · cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
      cases ht : decide (0<t) <;>
      simp only [sep,neg,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,ht] at h ⊢ <;> first | contradiction | decide | exact h
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 320 ≤ i)] at h

private lemma sep_binary (t d : Bool) (a b : Sig) (i : Nat)
    (h : (sep t (bin d a b)).getLsbD i = true) :
    (sep t a).getLsbD i = true ∨ (sep t b).getLsbD i = true := by
  by_cases hi : i < 320
  · cases t <;> cases d <;>
      cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
      cases hu : b.1.getLsbD i <;> cases hv : b.2.getLsbD i <;>
      simp only [sep,bin,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,hu,hv] at h ⊢ <;> first | contradiction | decide | exact h
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 320 ≤ i)] at h

private lemma sep_weaken (t : Nat) (a : Sig) (i : Nat) (hi : i < 320)
    (h : (sep (decide (0<t)) a).getLsbD i = true) : (sep true a).getLsbD i = true := by
  cases ht : decide (0<t) <;> cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
    simp only [sep,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,ht] at h ⊢ <;> first | contradiction | decide | exact h

private lemma live_sep {k t S} (h : Live k t S) (i : Nat) (hi : i < 320) :
    ∃ a ∈ S, (sep (decide (0<t)) a).getLsbD i = true := by
  induction h using liveInd with
  | stop =>
    refine ⟨target,by simp,?_⟩
    change (BitVec.allOnes 320 &&& ~~~(0 : B)).getLsbD i = true
    rw [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_allOnes (v := 320)] <;> simp [hi]
  | unary ha hf _ ih =>
    obtain ⟨x,hx,h⟩ := ih
    simp only [Finset.mem_insert] at hx
    simp only [Nat.zero_lt_succ,decide_true]
    rcases hx with rfl | hU
    · exact ⟨_,Finset.mem_insert_self _ _,sep_unary _ _ _ h⟩
    · exact ⟨x,Finset.mem_insert_of_mem hU,sep_weaken _ _ _ hi h⟩
  | binary ha hb hab hf _ ih =>
    obtain ⟨x,hx,h⟩ := ih
    rcases Finset.mem_insert.mp hx with rfl | hU
    · rcases sep_binary _ _ _ _ _ h with h | h
      · exact ⟨_,Finset.mem_insert_self _ _,h⟩
      · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),h⟩
    · exact ⟨x,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),h⟩
private lemma mem_unionSep (d : Bool) (v : List Sig) (i : Nat) :
    (unionSep d v).getLsbD i = true ↔ ∃ a ∈ v, (sep d a).getLsbD i = true := by
  induction v with
  | nil => simp [unionSep]
  | cons a v ih => simp only [unionSep,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp] <;> aesop

private lemma live_cover {k t S} {v : List Sig} (h : Live k t S) (he : v.toFinset=S) :
    unionSep (decide (0<t)) v = top := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨a,hm,ha⟩ := live_sep h i hi
  have hmem : a ∈ v := List.mem_toFinset.mp (he.symm ▸ hm)
  simpa only [top,BitVec.getLsbD_allOnes,hi,decide_true] using (mem_unionSep _ _ _).2 ⟨a,hmem,ha⟩

private lemma union_append (d : Bool) (l r : List Sig) :
    unionSep d (l++r) = unionSep d l ||| unionSep d r := by
  induction l with
  | nil => simp [unionSep]
  | cons a l ih => simp [unionSep,ih,BitVec.or_assoc]

def keepOf (U : Finset Sig) (del : List Sig) : List Sig := del.filter (fun a => decide (a ∈ U))

private lemma edit_list {v del : List Sig} {U : Finset Sig}
    (hv : v.Nodup) (hd : del.Nodup) (he : v.toFinset = del.toFinset ∪ U) :
    (keepOf U del ++ dropped del v).Nodup ∧ (keepOf U del ++ dropped del v).toFinset = U := by
  have memv (x : Sig) : x ∈ v ↔ x ∈ del ∨ x ∈ U := by
    change x ∈ v ↔ _
    rw [← List.mem_toFinset,he]
    simp
  constructor
  · rw [List.nodup_append]
    refine ⟨hd.filter _,hv.filter _,?_⟩
    intro a ha b hb eq
    subst b
    simp [keepOf] at ha
    simp [dropped] at hb
    exact hb.2 ha.1
  · ext x
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,keepOf,dropped,decide_eq_true_eq,
      Bool.not_eq_true',List.contains_eq_mem,memv]
    by_cases h : x ∈ del <;> simp_all

private lemma recover_perm (del v : List Sig) (hv : v.Nodup) (hd : del.Nodup)
    (hs : ∀ x ∈ del, x ∈ v) : v.Perm (del ++ dropped del v) := by
  apply List.perm_of_nodup_nodup_toFinset_eq hv
  · rw [List.nodup_append]
    refine ⟨hd,hv.filter _,?_⟩
    intro a ha b hb e
    subst b
    simp [dropped] at hb
    exact hb.2 ha
  · ext x
    simp only [List.mem_toFinset,List.mem_append,dropped,List.mem_filter,Bool.not_eq_true',
      List.contains_eq_mem,decide_eq_false_iff_not]
    by_cases h : x ∈ del <;> simp_all

private lemma one_rest (d : Bool) {v : List Sig} {a : Sig} (hv : v.Nodup) (ha : a ∈ v) :
    v.length-1=(dropped [a] v).length ∧
      takeOne (coverage d v) (sep d a)=unionSep d (dropped [a] v) := by
  have p := recover_perm [a] v hv (by simp) (by simpa using ha)
  constructor
  · have l := p.length_eq; simp at l; omega
  · rw [cov_perm d p]
    exact (cov_one _ _).trans (cov_union _ _)

private lemma two_rest (d : Bool) {v : List Sig} {a b : Sig} (hv : v.Nodup)
    (ha : a ∈ v) (hb : b ∈ v) (hab : a ≠ b) :
    v.length-2=(dropped [a,b] v).length ∧
      takeTwo (coverage d v) (sep d a) (sep d b)=unionSep d (dropped [a,b] v) := by
  have p := recover_perm [a,b] v hv (by simp [hab]) (by simp [ha,hb])
  constructor
  · have l := p.length_eq; simp at l; omega
  · rw [cov_perm d p]
    exact (cov_two _ _ _).trans (cov_union _ _)

open PEqualNP.CircuitLowerBounds

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (bin false) one
  | .or => xs.foldr (bin true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v

private lemma get_rep (w : List Sig) (i : Nat) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun h => h.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)

private lemma bin_laws (a : Sig) :
    bin false a one = a ∧ bin true a zero = a ∧
    bin false a zero = zero ∧ bin true a one = one ∧
    bin false a a = a ∧ bin true a a = a := by
  obtain ⟨p,n⟩ := a
  simp only [bin,one,zero,top,reduceCtorEq,ite_true,ite_false,BitVec.and_allOnes,BitVec.or_allOnes,BitVec.and_zero,BitVec.or_zero,BitVec.and_self,BitVec.or_self,Prod.mk.injEq,and_self] <;> simp

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one,top]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def isNot (op : GateOp) : Bool := match op with | .not => true | _ => false

lemma isNot_iff (op : GateOp) : isNot op = true ↔ op = .not := by cases op <;> simp [isNot]

def witness (allow : Bool) (w : List Sig) (z : Sig) : Prop :=
  (allow = true ∧ ∃ a ∈ w, proper a ∧ z = neg a) ∨
  (∃ d a b, a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b)

private lemma bin_rep {w a b} (d : Bool) (ha : represented w a) (hb : represented w b) :
    represented w (bin d a b) ∨ witness false w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a0,az,ao,aa,aa'⟩ := bin_laws a
  obtain ⟨b1,b0,bz,bo,bb,bb'⟩ := bin_laws b
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · rw [bin_comm]; cases d <;> simp_all
  · rw [bin_comm]; cases d <;> simp_all
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · cases d <;> simp_all
  · cases d <;> simp_all
  by_cases he : a=b
  · subst b; cases d <;> simp_all
  exact Or.inr (Or.inr ⟨d,a,b,ham,hbm,hap,hbp,he,rfl⟩)

private lemma gate_rep (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2) :
    represented w (gv w g) ∨ witness (isNot g.op) w (gv w g) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  have nx (a : Sig) (ha : represented w a) : represented w (neg a) ∨ witness true w (neg a) := by
    rcases operand_cases ha with rfl | rfl | ⟨hm,hp⟩
    · exact Or.inl (neg_laws.1 ▸ ro)
    · exact Or.inl (neg_laws.2 ▸ rz)
    · exact Or.inr (Or.inl ⟨rfl,a,hm,hp,rfl⟩)
  cases l with
  | nil =>
    rcases ho with rfl | rfl | rfl
    · exact Or.inl ro
    · exact Or.inl rz
    · exact nx _ rz
  | cons i l =>
    cases l with
    | nil =>
      rcases ho with rfl | rfl | rfl
      · simpa only [gv,isNot,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).1] using Or.inl (b := witness false w (w.getD i zero)) (get_rep w i)
      · simpa only [gv,isNot,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).2.1] using Or.inl (b := witness false w (w.getD i zero)) (get_rep w i)
      · exact nx _ (get_rep w i)
    | cons j l =>
      cases l with
      | cons a l => simp at hl
      | nil =>
        rcases ho with rfl | rfl | rfl
        · simpa only [gv,isNot,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).1] using bin_rep false (get_rep w i) (get_rep w j)
        · simpa only [gv,isNot,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).2.1] using bin_rep true (get_rep w i) (get_rep w j)
        · exact nx _ (get_rep w i)

private lemma pull_gate {flag : Bool} {w : List Sig} {z : Sig} {k t S} (h : Live k t S)
    (hz : represented w z ∨ witness flag w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ t' ≤ t+flag.toNat ∧ Live k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | (⟨flagOn,a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (neg a)
        have ht : Live k t (insert (neg a) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : neg a ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,by simp [flagOn],Live.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live k t (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,by omega,Live.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (hout : target ∈ execute gs w) :
    ∃ k t S, k ≤ gs.length ∧ t ≤ gs.countP (fun g => isNot g.op) ∧ Live k t S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0,0,{target},by simp,by simp,Live.stop,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,t,S,hk,hcount,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha])) hout
    obtain ⟨l,u,T,hl,hcnt,hu,hT⟩ := pull_gate ht (gate_rep w g (legal g (by simp))) hs
    refine ⟨l,u,T,by simp; omega,?_,hu,hT⟩
    cases hf : isNot g.op <;> simp [List.countP_cons,hf] at hcnt ⊢ <;> omega

def bit (side : Bool) (i : Fin 320) (a : Sig) : Bool :=
  (if side then a.1 else a.2).getLsbD i.val

private lemma bit_zero (s i) : bit s i zero = false := by cases s <;> simp [bit,zero]
private lemma bit_one (s i) : bit s i one = true := by
  cases s <;> change (BitVec.allOnes 320).getLsbD i.val = true <;> rw [BitVec.getLsbD_allOnes] <;> simp
private lemma bit_neg (s i) (a : Sig) : bit s i (neg a) = !(bit s i a) := by
  cases s <;> simp only [bit,neg,reduceCtorEq,ite_true,ite_false,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bit_bin (s i d) (a b : Sig) : bit s i (bin d a b) =
    (if d then bit s i a || bit s i b else bit s i a && bit s i b) := by
  cases s <;> cases d <;> simp only [bit,bin,reduceCtorEq,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_or]

private lemma b_read (s i) (w : List Sig) (j : Nat) :
    (w.map (bit s i)).getD j false = bit s i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _ _).symm
  | some a => rfl

private lemma run_bit (s i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit s i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit s i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _ _
    | cons a l ih =>
      change bit s i (bin false _ _) = (_ && _)
      rw [bit_bin]; exact congrArg (fun x => bit s i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _ _
    | cons a l ih =>
      change bit s i (bin true _ _) = (_ || _)
      rw [bit_bin]; exact congrArg (fun x => bit s i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit s i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _ _

private lemma execute_bits (gs : List Gate) (s i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit s i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit s i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit s i g w (hg g (by simp))]

def evalT {n : Nat} (T : ℕ) (x : Fin n → Bool) := Nat.testBit T (∑ i : Fin n, if x i then 2 ^ (i : ℕ) else 0)
def sample {n : Nat} (raw : List Sig) (s : Bool) (i : Fin 320) (j : Fin n) := bit s i (raw.getD j.val zero)
private lemma sample_list {n : Nat} (raw : List Sig) (raw_id : List.ofFn (fun j : Fin n => raw.getD j.val zero) = raw) (s i) : List.ofFn (sample (n := n) raw s i) = raw.map (bit s i) := by
  calc
    _ = (List.ofFn (fun j : Fin n => raw.getD j.val zero)).map (bit s i) := by rw [List.map_ofFn]; rfl
    _ = _ := by rw [raw_id]

private lemma necessaryMonotone (raw : List Sig) (every_input : raw.all (fun a => unionSep false (raw.erase a) != top) = true) {k S} (l : Live k 0 S) (hs : ∀ a ∈ S, a ∈ raw) : raw.toFinset=S := by
  ext a
  rw [List.mem_toFinset]
  refine ⟨fun hr => ?_,hs a⟩
  by_contra hn
  have fail := List.all_eq_true.mp every_input a hr
  have cov : unionSep false (raw.erase a) = top := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    obtain ⟨b,hb,h⟩ := live_sep l i hi
    have ba : b ≠ a := fun he => hn (he ▸ hb)
    have hm := (List.mem_erase_of_ne ba).mpr (hs _ hb)
    have eq := (mem_unionSep false _ _).mpr ⟨b,hm,by simpa using h⟩
    simpa only [top,BitVec.getLsbD_allOnes,hi,decide_true] using eq
  simp [cov] at fail

def special : List Sig := []
def gateAvailable (v : List Sig) (g : Sig) : Bool :=
  !(v.contains g) && g != zero && g != one

def tryGate (k t : Nat) (r : List Sig → Bool) (v rest : List Sig) (n : Nat) (c : B) (g : Sig)
    (keep : List (List Sig)) : Bool :=
  let d := decide (0<t)
  let base := sep d g ||| c
  if n = k-t then
    base == top && gateAvailable v g && r (g::rest)
  else keep.any (fun h => decide (n+h.length+1 ≤ k-t+1) &&
    (base ||| unionSep d h == top) && gateAvailable v g && r (g::(h++rest)))

def unaryAt (k t : Nat) (r : List Sig → Bool) (v : List Sig) (c : Cov) (a : Sig) : Bool :=
  !(special.contains a) &&
    tryGate k t r v (dropped [a] v) (v.length-1) (takeOne c (sep (decide (0<t)) a)) (neg a) [[],[a]]

def unaryMoves (k t : Nat) (r : List Sig → Bool) (v : List Sig) : Bool :=
  let c := coverage (decide (0<t)) v
  v.any (unaryAt k t r v c)

def allowedKeeps (a b : Sig) : List (List Sig) :=
  [[],[a],[b],[a,b]].filter (fun w => w.all fun x => !(special.contains x))

def fastBinary (r : List Sig → Bool) (v : List Sig) (a b : Sig) (ua ub : B) : Bool :=
  let rest := dropped [a,b] v
  let use := fun (g : Sig) => gateAvailable v g && r (g::rest)
  ((ua &&& ~~~b.1) == 0 && (ub &&& ~~~a.1) == 0 &&
    !(special.contains a) && !(special.contains b) && use (bin false a b)) ||
    ((ua &&& b.2) == 0 && (ub &&& a.2) == 0 && use (bin true a b))

def slowBinary (k t : Nat) (r : List Sig → Bool) (v : List Sig) (c : Cov) (a b : Sig) : Bool :=
  let rest := dropped [a,b] v
  let mask := takeTwo c (sep (decide (0<t)) a) (sep (decide (0<t)) b)
  ((!(special.contains a) && !(special.contains b)) &&
    tryGate k t r v rest (v.length-2) mask (bin false a b) [[],[a],[b],[a,b]]) ||
    tryGate k t r v rest (v.length-2) mask (bin true a b) (allowedKeeps a b)

def scanPairs {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => false
  | a :: t => t.any (p a) || scanPairs p t

lemma scanPairs_complete {α : Type} (p : α → α → Bool) {a b : α} {v : List α}
    (ha : a ∈ v) (hb : b ∈ v) (hne : a ≠ b)
    (hab : p a b = true) (hba : p b a = true) : scanPairs p v = true := by
  induction v with
  | nil => simp at ha
  | cons h v ih =>
    simp only [scanPairs, Bool.or_eq_true]
    by_cases eqA : a = h
    · subst h
      exact Or.inl (List.any_eq_true.mpr ⟨b, (List.mem_cons.mp hb).resolve_left (Ne.symm hne), hab⟩)
    · have ha' := (List.mem_cons.mp ha).resolve_left eqA
      by_cases eqB : b = h
      · subst h
        exact Or.inl (List.any_eq_true.mpr ⟨a, ha', hba⟩)
      · exact Or.inr (ih ha' ((List.mem_cons.mp hb).resolve_left eqB))

def binaryMoves (k t : Nat) (r : List Sig → Bool) (v : List Sig) : Bool :=
  let c := coverage (decide (0<t)) v
  scanPairs (slowBinary k t r v c) v

def stepTest (k t : Nat) (v : List Sig) (u b : List Sig → Bool) : Bool :=
  if t>k+1 ∨ v.length>k+1-t+1 then false else
    v == [target] || (decide (0<t) && unaryMoves k (t-1) u v) || binaryMoves k t b v

def search : Nat → Nat → List Sig → Bool
  | 0, _, v => v == [target]
  | k+1,t,v => stepTest k t v (search k (t-1)) (search k t)

private lemma gate_found {k t m : Nat} {v rest h : List Sig} {g : Sig} {opts : List (List Sig)}
    {S : Finset Sig} {r : List Sig → Bool} (l : Live m t S)
    (hle : m ≤ k) (hp : proper g) (ha : g ∉ v) (hh : h ∈ opts)
    (hn : (g::(h++rest)).Nodup) (he : (g::(h++rest)).toFinset=S)
    (hr : r (g::(h++rest)) = true) : tryGate k t r v rest rest.length (unionSep (decide (0<t)) rest) g opts = true := by
  obtain ⟨ht,hc⟩ := live_size l
  rw [←he,List.toFinset_card_of_nodup hn] at hc
  simp only [List.length_cons,List.length_append] at hc
  have hl : rest.length+h.length+1 ≤ k-t+1 := by omega
  have cv := live_cover l he
  rw [unionSep,union_append] at cv
  have cov : (sep (decide (0<t)) g ||| unionSep (decide (0<t)) rest) ||| unionSep (decide (0<t)) h = top := by
    rw [← cv]; ac_rfl
  by_cases tight : rest.length=k-t
  · have hz : h.length=0 := by omega
    have hem : h=[] := List.length_eq_zero_iff.mp hz
    subst h
    have ok : sep (decide (0<t)) g ||| unionSep (decide (0<t)) rest = top := by
      simpa [unionSep] using cov
    simp [tryGate,tight,ok,gateAvailable,ha,hp.1,hp.2,hr] at *
  · have hav : gateAvailable v g = true := by simp [gateAvailable, ha, hp.1, hp.2]
    simp only [tryGate, ite_eq_right tight, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, hav, and_true]
    exact ⟨h,hh,⟨hl,cov⟩,hr⟩

private lemma unique_needed (c : Cov) (a b : Sig) (op : Bool)
    (h : sep false (bin op a b) ||| takeTwo c (sep false a) (sep false b)=top) :
    ((c.2.1 &&& sep false a) &&& (if op then b.2 else ~~~b.1)) |||
    ((c.2.1 &&& sep false b) &&& (if op then a.2 else ~~~a.1))=0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hh := congrArg (fun z : B => z.getLsbD i) h
  clear h
  cases op <;> simp only [sep,bin,ite_false,ite_true,takeTwo,top,BitVec.getLsbD_allOnes,
    BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,BitVec.getLsbD_zero,
    reduceCtorEq,hi,decide_true,Bool.true_and] at hh ⊢ <;>
    cases ax : a.1.getLsbD i <;> cases ay : a.2.getLsbD i <;>
    cases bx : b.1.getLsbD i <;> cases byy : b.2.getLsbD i <;>
    cases um : c.2.1.getLsbD i <;> simp [ax,ay,bx,byy,um] at hh ⊢

private lemma fast_ok {k r v c a b}
    (hlen : v.length-2=k) (h : slowBinary k 0 r v c a b = true) :
    fastBinary r v a b (c.2.1 &&& sep false a) (c.2.1 &&& sep false b) = true := by
  simp only [slowBinary,tryGate,Nat.sub_zero,hlen,ite_true,decide_false,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq] at h
  simp only [fastBinary, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  rcases h with ⟨⟨ha,hb⟩,⟨hc,hav⟩,hr⟩ | ⟨⟨hc,hav⟩,hr⟩
  · obtain ⟨h1,h2⟩ := BitVec.or_eq_zero_iff.mp (unique_needed c a b false hc)
    exact Or.inl ⟨⟨⟨⟨h1,h2⟩,ha⟩,hb⟩,hav,hr⟩
  · obtain ⟨h1,h2⟩ := BitVec.or_eq_zero_iff.mp (unique_needed c a b true hc)
    exact Or.inr ⟨⟨h1,h2⟩,hav,hr⟩

private lemma unary_found {m t k : Nat} {U : Finset Sig} {a : Sig} {v : List Sig}
    {r : List Sig → Bool}
    (hv : v.Nodup) (he : v.toFinset = insert a U) (hle : m ≤ k)
    (fresh : neg a ∉ insert a U) (ha : a ∉ special) (l : Live m t (insert (neg a) U))
    (ih : ∀ v : List Sig, v.Nodup → v.toFinset = insert (neg a) U → r v = true) :
    unaryMoves k t r v = true := by
  let h := keepOf U [a]
  let rest := dropped [a] v
  have ah : a ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
  obtain ⟨hn,eq⟩ := edit_list (del := [a]) (U := U) hv (by simp) (by simpa using he)
  change (h++rest).Nodup at hn
  change (h++rest).toFinset=U at eq
  have nn : neg a ∉ v := fun hm => fresh (he ▸ List.mem_toFinset.mpr hm)
  have nz : neg a ∉ U := fun hm => fresh (Finset.mem_insert_of_mem hm)
  have hnd : (neg a::(h++rest)).Nodup := List.nodup_cons.mpr ⟨fun hm => nz (eq ▸ List.mem_toFinset.mpr hm),hn⟩
  have e : (neg a::(h++rest)).toFinset=insert (neg a) U := by rw [List.toFinset_cons,eq]
  have opts : h ∈ [[],[a]] := by by_cases hm : a ∈ U <;> simp [h,keepOf,hm]
  apply List.any_eq_true.mpr
  refine ⟨a,ah,?_⟩
  unfold unaryAt
  obtain ⟨hlen,hmask⟩ := one_rest (decide (0<t)) hv ah
  rw [hlen,hmask]
  apply Bool.and_eq_true_iff.mpr
  exact ⟨by simp [ha], gate_found l hle (live_proper l _ (Finset.mem_insert_self _ _)) nn opts hnd e (ih _ hnd e)⟩

private lemma slow_found {m t k : Nat} {U : Finset Sig} {a b : Sig} {d : Bool} {v : List Sig}
    {r : List Sig → Bool}
    (hv : v.Nodup) (he : v.toFinset = insert a (insert b U)) (hle : m ≤ k)
    (hab : a≠b) (fresh : bin d a b ∉ insert a (insert b U))
    (hra : a ∈ special → d = true ∧ a ∉ U)
    (hrb : b ∈ special → d = true ∧ b ∉ U)
    (l : Live m t (insert (bin d a b) U))
    (ih : ∀ v : List Sig, v.Nodup → v.toFinset = insert (bin d a b) U → r v = true) :
    slowBinary k t r v (coverage (decide (0<t)) v) a b = true := by
  let g := bin d a b
  let h := keepOf U [a,b]
  let rest := dropped [a,b] v
  have ah : a ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
  have bh : b ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨hn,eq⟩ := edit_list (del := [a,b]) (U := U) hv (by simp [hab]) (by simpa using he)
  change (h++rest).Nodup at hn
  change (h++rest).toFinset=U at eq
  have nn : g ∉ v := fun hm => fresh (he ▸ List.mem_toFinset.mpr hm)
  have nz : g ∉ U := fun hm => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  have hnd : (g::(h++rest)).Nodup := List.nodup_cons.mpr ⟨fun hm => nz (eq ▸ List.mem_toFinset.mpr hm),hn⟩
  have e : (g::(h++rest)).toFinset=insert g U := by rw [List.toFinset_cons,eq]
  have opts : h ∈ [[],[a],[b],[a,b]] := by
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [h,keepOf,ha,hb]
  have allow : h ∈ allowedKeeps a b := by
    apply List.mem_filter.mpr
    refine ⟨opts,List.all_eq_true.mpr (fun x hx => ?_)⟩
    have hm : x ∈ U := (List.mem_filter.mp hx).2 |> of_decide_eq_true
    rcases List.mem_cons.mp (List.mem_filter.mp hx).1 with rfl | hx
    · simpa using fun ha : x ∈ special => (hra ha).2 hm
    · obtain rfl := List.mem_singleton.mp hx
      simpa using fun hb : x ∈ special => (hrb hb).2 hm
  obtain ⟨hlen,hmask⟩ := two_rest (decide (0<t)) hv ah bh hab
  unfold slowBinary
  dsimp only
  rw [hlen,hmask]
  cases d with
  | false =>
    have na : a ∉ special := fun ha => Bool.false_ne_true (hra ha).1
    have nb : b ∉ special := fun hb => Bool.false_ne_true (hrb hb).1
    apply Bool.or_eq_true_iff.mpr
    left
    exact Bool.and_eq_true_iff.mpr ⟨by simp [na,nb],
      gate_found l hle (live_proper l _ (Finset.mem_insert_self _ _)) nn opts hnd e (ih _ hnd e)⟩
  | true =>
    apply Bool.or_eq_true_iff.mpr
    right
    exact gate_found l hle (live_proper l _ (Finset.mem_insert_self _ _)) nn allow hnd e (ih _ hnd e)

private lemma binary_found {m t k : Nat} {U : Finset Sig} {a b : Sig} {d : Bool} {v : List Sig}
    {r : List Sig → Bool}
    (hv : v.Nodup) (he : v.toFinset = insert a (insert b U)) (hle : m ≤ k)
    (hab : a≠b) (fresh : bin d a b ∉ insert a (insert b U))
    (hra : a ∈ special → d = true ∧ a ∉ U)
    (hrb : b ∈ special → d = true ∧ b ∉ U)
    (l : Live m t (insert (bin d a b) U))
    (ih : ∀ v : List Sig, v.Nodup → v.toFinset = insert (bin d a b) U → r v = true) :
    binaryMoves k t r v = true := by
  have ah : a ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
  have bh : b ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h1 := slow_found hv he hle hab fresh hra hrb l ih
  have e' : v.toFinset = insert b (insert a U) := by rwa [Finset.insert_comm b a]
  have hf : bin d b a ∉ insert b (insert a U) := by rwa [bin_comm d b a, Finset.insert_comm b a]
  have ht : Live m t (insert (bin d b a) U) := by rwa [bin_comm d b a]
  have h2 := slow_found hv e' hle hab.symm hf hrb hra ht (by simpa only [bin_comm d b a] using ih)
  exact scanPairs_complete _ ah bh hab h1 h2

private lemma reduced_step {m t S : Nat} {s : Finset Sig} {v : List Sig} {u b : List Sig → Bool}
    (h : Live m t s) (hb : m ≤ S+1) (hv : v.Nodup) (he : v.toFinset = s)
    (hu : ∀ w, w.Nodup → ∀ l ≤ S, Live l (t-1) w.toFinset → u w = true)
    (hb' : ∀ w, w.Nodup → ∀ l ≤ S, Live l t w.toFinset → b w = true) :
    stepTest S t v u b = true := by
  have size := live_size h
  rw [← he, List.toFinset_card_of_nodup hv] at size
  rw [stepTest, if_neg (by omega)]
  induction h using liveCases with
  | stop =>
    have p : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hv (by simp) (by simp [he])
    have eq := List.perm_singleton.mp p
    simp [eq]
  | @unary m t U a ha hf tail =>
    apply Bool.or_eq_true_iff.mpr
    left
    apply Bool.or_eq_true_iff.mpr
    right
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simp, unary_found hv he (by omega) hf (by simp [special]) tail ?_⟩
    intro w hn hs
    exact hu w hn m (by omega) (hs.symm ▸ tail)
  | @binary m t U a b d ha hc hab hf tail =>
    apply Bool.or_eq_true_iff.mpr
    right
    apply binary_found hv he (by omega) hab hf (by simp [special]) (by simp [special]) tail
    intro w hn hs
    exact hb' w hn m (by omega) (hs.symm ▸ tail)

lemma search_complete {m t : Nat} {S : Finset Sig} (h : Live m t S) (k : Nat) (hk : m ≤ k)
    (v : List Sig) (hv : v.Nodup) (hs : v.toFinset = S) : search k t v = true := by
  induction k generalizing m t S v with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    obtain ⟨rfl,rfl⟩ := h
    have p : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hv (by simp) (by simp [hs])
    simp [search, List.perm_singleton.mp p]
  | succ k ih =>
    rw [search]
    apply reduced_step h hk hv hs <;>
      exact fun w hn l hl hh => ih hh hl w hn rfl


def raw : List Sig := [
  ((0xfffffffffffffff : B), (0x7000070000700007 ||| (0x700007000070000 <<< 64) ||| (0x70000700007000 <<< 128) ||| (0x7000070000700 <<< 192) ||| (0x700007000070 <<< 256) : B)),
  ((0xf000000000000000 ||| (0xffffffffffffff <<< 64) : B), (0x8000380003800038 ||| (0x3800038000380003 <<< 64) ||| (0x380003800038000 <<< 128) ||| (0x38000380003800 <<< 192) ||| (0x3800038000380 <<< 256) : B)),
  (((0xff00000000000000 <<< 64) ||| (0xfffffffffffff <<< 128) : B), (0x1c0001c0001c0 ||| (0xc0001c0001c0001c <<< 64) ||| (0x1c0001c0001c0001 <<< 128) ||| (0x1c0001c0001c000 <<< 192) ||| (0x1c0001c0001c00 <<< 256) : B)),
  (((0xfff0000000000000 <<< 128) ||| (0xfffffff <<< 192) : B), (0x1e0001e0001e00 ||| (0x1e0001e0001e0 <<< 64) ||| (0xe0001e0001e0001e <<< 128) ||| (0x1e0001e0001e0001 <<< 192) ||| (0x1e0001e0001e000 <<< 256) : B)),
  (((0xfffffffff0000000 <<< 192) ||| (0xffffff <<< 256) : B), (0xe0000e0000e000 ||| (0xe0000e0000e00 <<< 64) ||| (0xe0000e0000e0 <<< 128) ||| (0xe0000e0000e0000e <<< 192) ||| (0xe0000e0000e0000 <<< 256) : B)),
  (((0xffffffffff000000 <<< 256) : B), (0xf0000f0000f0000 ||| (0xf0000f0000f000 <<< 64) ||| (0xf0000f0000f00 <<< 128) ||| (0xf0000f0000f0 <<< 192) ||| (0xf0000f0000f0000f <<< 256) : B)),
  ((0xf0000000000fffff ||| (0xff0000000000ffff <<< 64) ||| (0xfff0000000000fff <<< 128) ||| (0xfffff00000ff <<< 192) ||| (0xfffff000000 <<< 256) : B), (0 : B)),
  (((0xfffff0000 <<< 64) ||| (0xfffff00000000000 <<< 256) : B), (0x1022410224102241 ||| (0x4102241022410224 <<< 64) ||| (0x2410224102241022 <<< 128) ||| (0x2241022410224102 <<< 192) ||| (0x224102241022410 <<< 256) : B)),
  (((0xfffff000000000 <<< 64) : B), (0x2144821448214482 ||| (0x8214482144821448 <<< 64) ||| (0x4821448214482144 <<< 128) ||| (0x4482144821448214 <<< 192) ||| (0x1448214482144821 <<< 256) : B)),
  ((0xfffff00000 ||| (0xfffff000 <<< 128) : B), (0x8288082880828808 ||| (0x828808288082880 <<< 64) ||| (0x8082880828808288 <<< 128) ||| (0x8808288082880828 <<< 192) ||| (0x2880828808288082 <<< 256) : B)),
  ((0xfffff0000000000 ||| (0xffff00000fffff00 <<< 192) ||| (0xf <<< 256) : B), (0x401104011040110 ||| (0x1040110401104011 <<< 64) ||| (0x1104011040110401 <<< 128) ||| (0x110401104011040 <<< 192) ||| (0x4011040110401104 <<< 256) : B)),
  (((0xfffff00000000 <<< 128) ||| (0xfffff0 <<< 256) : B), (0x4810248102481024 ||| (0x2481024810248102 <<< 64) ||| (0x248102481024810 <<< 128) ||| (0x1024810248102481 <<< 192) ||| (0x8102481024810248 <<< 256) : B))]

def rowIndex (s : Bool) (i : Fin 320) : ℕ :=
  if s then ([0, 3, 4, 6, 7, 8, 12, 15, 17, 18, 22, 24, 28, 29, 30, 31] : List ℕ).getD (i.val / 20) 0
  else ([1, 2, 5, 9, 10, 11, 13, 14, 16, 19, 20, 21, 23, 25, 26, 27, 32, 33, 34, 35] : List ℕ).getD (i.val % 20) 0

def rowLeft (s : Bool) (i : Fin 320) : Fin 6 := Fin.ofNat 6 (rowIndex s i / 6)
def rowRight (s : Bool) (i : Fin 320) : Fin 6 := Fin.ofNat 6 (rowIndex s i % 6)
def truth (i j : Fin 6) : Bool := Nat.testBit 4047933913 (6 * i.val + j.val)

theorem raw_id : List.ofFn (fun j : Fin 12 => raw.getD j.val zero) = raw := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem sample_agrees : ∀ s i, List.ofFn (sample (n := 12) raw s i) =
    PEqualNP.Represents.oneEach (rowLeft s i) (rowRight s i) ∧
    truth (rowLeft s i) (rowRight s i) = s := by
  decide +kernel

private lemma circuit_target (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (he : PEqualNP.Represents.Represents truth C) : target ∈ execute C.gates raw := by
  let w := execute C.gates raw
  have project (s i) : bit s i (w.getD C.output zero) = s := by
    rw [←b_read]
    change ((execute C.gates raw).map _).getD C.output false = _
    rw [execute_bits _ _ _ _ (fun g hg => (h g hg).1)]
    have eq := he (rowLeft s i) (rowRight s i)
    rw [← (sample_agrees s i).1] at eq
    rw [sample_list raw raw_id, (sample_agrees s i).2] at eq
    exact eq
  have et : w.getD C.output zero = target := by
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have p := project true ⟨i,hi⟩
      change (w.getD C.output zero).1.getLsbD i = true at p
      change _ = (BitVec.allOnes _).getLsbD _
      simpa only [BitVec.getLsbD_allOnes,hi,decide_true] using p
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have p := project false ⟨i,hi⟩
      change (w.getD C.output zero).2.getLsbD i = false at p
      have hz : (0 : B).getLsbD i=false := by simp
      exact p.trans hz.symm
  have rep := get_rep w C.output
  rw [et] at rep
  exact rep.resolve_right (fun hn => hn target_proper)



def zeros (τ : Sig → Sig) (S : Finset Sig) : ℕ :=
  (S.filter fun a => τ a = zero).card

private lemma zeros_insert_le (τ : Sig → Sig) (a : Sig) (U : Finset Sig) :
    zeros τ (insert a U) ≤ zeros τ U + 1 := by
  unfold zeros
  rw [Finset.filter_insert]
  split
  · exact Finset.card_insert_le _ _
  · omega

private lemma projected_zeros {τ : Sig → Sig} (τbin : ∀ d a b, τ (bin d a b) = bin d (τ a) (τ b))
    (d : Bool) (a b : Sig) (U : Finset Sig) (hf : bin d a b ∉ U) :
    zeros τ (insert a (insert b U)) ≤ zeros τ (insert (bin d a b) U) +
      if τ a = zero ∨ τ b = zero then 1 else 0 := by
  have rise : zeros τ U ≤ zeros τ (insert (bin d a b) U) := by
    apply Finset.card_le_card
    exact Finset.filter_subset_filter _ (Finset.subset_insert _ _)
  have za : zeros τ (insert a (insert b U)) ≤ zeros τ (insert b U) + 1 :=
    zeros_insert_le _ _ _
  have zb : zeros τ (insert b U) ≤ zeros τ U + 1 := zeros_insert_le _ _ _
  by_cases ha : τ a = zero <;> by_cases hb : τ b = zero
  · have hz : τ (bin d a b) = zero := by
      rw [τbin, ha, hb]
      cases d <;> simp [bin, zero]
    have count : zeros τ (insert (bin d a b) U) = zeros τ U + 1 := by
      unfold zeros
      rw [Finset.filter_insert, if_pos hz, Finset.card_insert_of_notMem]
      exact fun h => hf (Finset.mem_filter.mp h).1
    rw [if_pos (Or.inl ha), count]
    omega
  · have eq : zeros τ (insert b U) = zeros τ U := by
      unfold zeros
      rw [Finset.filter_insert, if_neg hb]
    rw [if_pos (Or.inl ha)]
    omega
  · have eq : zeros τ (insert a (insert b U)) = zeros τ (insert b U) := by
      unfold zeros
      rw [Finset.filter_insert, if_neg ha]
    rw [if_pos (Or.inr hb)]
    omega
  · have eq : zeros τ (insert a (insert b U)) = zeros τ U := by
      unfold zeros
      rw [Finset.filter_insert, if_neg ha, Finset.filter_insert, if_neg hb]
    rw [if_neg (not_or.mpr ⟨ha, hb⟩), eq, Nat.add_zero]
    exact rise

theorem project_live (τ : Sig → Sig) (τtarget : τ target = target)
    (τbin : ∀ d a b, τ (bin d a b) = bin d (τ a) (τ b)) {k S} (h : Live k 0 S) :
    ∃ l T, l + zeros τ S ≤ k ∧ Live l 0 T ∧ T ⊆ S.image τ := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, rfl⟩ := h
    refine ⟨0, {target}, ?_, Live.stop, ?_⟩
    · simp [zeros, τtarget, target_proper.1]
    · simp [τtarget]
  | succ k ih =>
    rcases h with ⟨u, U, a, impossible, _⟩ | ⟨U, a, b, d, rfl, pa, pb, diff, fresh, tail⟩
    · omega
    let z := bin d a b
    let w := ((insert a (insert b U)).image τ).toList
    obtain ⟨l,T,hcount,live,hsub⟩ := ih tail
    have ha : τ a ∈ w := Finset.mem_toList.mpr (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
    have hb : τ b ∈ w := Finset.mem_toList.mpr (Finset.mem_image_of_mem _
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have sub : ∀ v ∈ T, v ∈ w ++ [τ z] := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hsub hv)
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact List.mem_append_left _ (Finset.mem_toList.mpr (Finset.mem_image_of_mem _
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))))
    have count := projected_zeros τbin d a b U
      (fun hh => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hh)))
    by_cases hz : τ a = zero ∨ τ b = zero
    · have resolved : represented w (τ z) := by
        change represented w (τ (bin d a b))
        rw [τbin]
        rcases hz with hh | hh
        · rw [hh, bin_comm]
          cases d
          · rw [(bin_laws (τ b)).2.2.1]
            exact Or.inr (fun p => p.1 rfl)
          · rw [(bin_laws (τ b)).2.1]
            exact Or.inl hb
        · rw [hh]
          cases d
          · rw [(bin_laws (τ a)).2.2.1]
            exact Or.inr (fun p => p.1 rfl)
          · rw [(bin_laws (τ a)).2.1]
            exact Or.inl ha
      refine ⟨l, T, ?_, live, ?_⟩
      · rw [if_pos hz] at count
        omega
      · intro v hv
        have hmem : v ∈ w := by
          rcases List.mem_append.mp (sub v hv) with hm | hm
          · exact hm
          · obtain rfl := List.mem_singleton.mp hm
            exact resolved.resolve_right (fun nh => nh (live_proper live _ hv))
        exact Finset.mem_toList.mp hmem
    · have rep : represented w (τ z) ∨ witness false w (τ z) := by
        change represented w (τ (bin d a b)) ∨ witness false w (τ (bin d a b))
        rw [τbin]
        exact bin_rep d (Or.inl ha) (Or.inl hb)
      obtain ⟨l',t',V,hl',ht',live',hV⟩ := pull_gate live rep sub
      have ht : t' = 0 := by simp at ht'; exact ht'
      subst t'
      refine ⟨l',V,?_,live', fun v hv => Finset.mem_toList.mp (hV v hv)⟩
      rw [if_neg hz, Nat.add_zero] at count
      omega

def pickBit (pick : Fin 320 → Fin 320) (a : B) : B :=
  (BitVec.ofBoolListLE (List.ofFn fun i => a.getLsbD (pick i).val)).cast List.length_ofFn

private theorem pickBit_lsb (pick : Fin 320 → Fin 320) (a : B) (i : ℕ) (hi : i < 320) :
    (pickBit pick a).getLsbD i = a.getLsbD (pick ⟨i,hi⟩).val := by
  simp only [pickBit, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_true, Option.getD_some]

def project (pick : Bool → Fin 320 → Fin 320) (a : Sig) : Sig :=
  (pickBit (pick true) a.1, pickBit (pick false) a.2)

theorem project_target (pick : Bool → Fin 320 → Fin 320) : project pick target = target := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · change (pickBit (pick true) top).getLsbD i = top.getLsbD i
    rw [pickBit_lsb _ _ i hi]
    simp only [top, BitVec.getLsbD_allOnes, hi, (pick true ⟨i,hi⟩).isLt, decide_true]
  · change (pickBit (pick false) 0).getLsbD i = (0 : B).getLsbD i
    rw [pickBit_lsb _ _ i hi]
    change (0#320).getLsbD _ = (0#320).getLsbD _
    rw [BitVec.getLsbD_zero, BitVec.getLsbD_zero]

theorem project_bin (pick : Bool → Fin 320 → Fin 320) (d : Bool) (a b : Sig) :
    project pick (bin d a b) = bin d (project pick a) (project pick b) := by
  cases d <;> apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [bin, project, reduceCtorEq, ite_true, ite_false, pickBit_lsb, hi,
      BitVec.getLsbD_and, BitVec.getLsbD_or]


def pick (side : Bool) (i : Fin 320) : Fin 320 :=
  Fin.ofNat 320 (if side then ([5, 15, 1, 2, 4, 7, 8, 12, 13] : List ℕ).getD ((i.val / 16) % 9) 0 * 20
    else ([0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 19] : List ℕ).getD (i.val % 16) 0)

def projectedRaw : List Sig := [
  ((0xffffffff00000000 ||| (0xffff000000000000 <<< 128) ||| (0xffff <<< 192) : B), (0x7000700070007 ||| (0x7000700070007 <<< 64) ||| (0x7000700070007 <<< 128) ||| (0x7000700070007 <<< 192) ||| (0x7000700070007 <<< 256) : B)),
  ((0xffff ||| (0xffff <<< 64) ||| (0xffff0000 <<< 128) ||| (0xffff0000 <<< 192) ||| (0xffff00000000 <<< 256) : B), (0x38003800380038 ||| (0x38003800380038 <<< 64) ||| (0x38003800380038 <<< 128) ||| (0x38003800380038 <<< 192) ||| (0x38003800380038 <<< 256) : B)),
  (((0xffffffff0000 <<< 64) ||| (0xffffffff00000000 <<< 192) : B), (0x1c001c001c001c0 ||| (0x1c001c001c001c0 <<< 64) ||| (0x1c001c001c001c0 <<< 128) ||| (0x1c001c001c001c0 <<< 192) ||| (0x1c001c001c001c0 <<< 256) : B)),
  zero,
  (((0xffff000000000000 <<< 64) ||| (0xffff <<< 128) ||| (0xffffffff <<< 256) : B), (0xe000e000e000e00 ||| (0xe000e000e000e00 <<< 64) ||| (0xe000e000e000e00 <<< 128) ||| (0xe000e000e000e00 <<< 192) ||| (0xe000e000e000e00 <<< 256) : B)),
  ((0xffff0000 ||| (0xffff00000000 <<< 128) ||| (0xffff000000000000 <<< 256) : B), (0xf000f000f000f000 ||| (0xf000f000f000f000 <<< 64) ||| (0xf000f000f000f000 <<< 128) ||| (0xf000f000f000f000 <<< 192) ||| (0xf000f000f000f000 <<< 256) : B)),
  zero,
  ((0xffff0000 ||| (0xffff <<< 64) ||| (0xffff00000000 <<< 128) ||| (0xffff0000 <<< 192) ||| (0xffff000000000000 <<< 256) : B), (0x241024102410241 ||| (0x241024102410241 <<< 64) ||| (0x241024102410241 <<< 128) ||| (0x241024102410241 <<< 192) ||| (0x241024102410241 <<< 256) : B)),
  ((0xffff ||| (0xffff0000 <<< 128) ||| (0xffff00000000 <<< 256) : B), (0x1482148214821482 ||| (0x1482148214821482 <<< 64) ||| (0x1482148214821482 <<< 128) ||| (0x1482148214821482 <<< 192) ||| (0x1482148214821482 <<< 256) : B)),
  ((0xffff00000000 ||| (0xffff0000 <<< 64) ||| (0xffff000000000000 <<< 128) ||| (0xffff00000000 <<< 192) : B), (0x2808280828082808 ||| (0x2808280828082808 <<< 64) ||| (0x2808280828082808 <<< 128) ||| (0x2808280828082808 <<< 192) ||| (0x2808280828082808 <<< 256) : B)),
  ((0xffff000000000000 ||| (0xffff000000000000 <<< 64) ||| (0xffff <<< 192) ||| (0xffff <<< 256) : B), (0x4110411041104110 ||| (0x4110411041104110 <<< 64) ||| (0x4110411041104110 <<< 128) ||| (0x4110411041104110 <<< 192) ||| (0x4110411041104110 <<< 256) : B)),
  (((0xffff00000000 <<< 64) ||| (0xffff <<< 128) ||| (0xffff000000000000 <<< 192) ||| (0xffff0000 <<< 256) : B), (0x8024802480248024 ||| (0x8024802480248024 <<< 64) ||| (0x8024802480248024 <<< 128) ||| (0x8024802480248024 <<< 192) ||| (0x8024802480248024 <<< 256) : B))]

def raw2 : List Sig := [
  ((0xffffffff00000000 ||| (0xffff000000000000 <<< 128) ||| (0xffff <<< 192) : B), (0x7000700070007 ||| (0x7000700070007 <<< 64) ||| (0x7000700070007 <<< 128) ||| (0x7000700070007 <<< 192) ||| (0x7000700070007 <<< 256) : B)),
  ((0xffff ||| (0xffff <<< 64) ||| (0xffff0000 <<< 128) ||| (0xffff0000 <<< 192) ||| (0xffff00000000 <<< 256) : B), (0x38003800380038 ||| (0x38003800380038 <<< 64) ||| (0x38003800380038 <<< 128) ||| (0x38003800380038 <<< 192) ||| (0x38003800380038 <<< 256) : B)),
  (((0xffffffff0000 <<< 64) ||| (0xffffffff00000000 <<< 192) : B), (0x1c001c001c001c0 ||| (0x1c001c001c001c0 <<< 64) ||| (0x1c001c001c001c0 <<< 128) ||| (0x1c001c001c001c0 <<< 192) ||| (0x1c001c001c001c0 <<< 256) : B)),
  (((0xffff000000000000 <<< 64) ||| (0xffff <<< 128) ||| (0xffffffff <<< 256) : B), (0xe000e000e000e00 ||| (0xe000e000e000e00 <<< 64) ||| (0xe000e000e000e00 <<< 128) ||| (0xe000e000e000e00 <<< 192) ||| (0xe000e000e000e00 <<< 256) : B)),
  ((0xffff0000 ||| (0xffff00000000 <<< 128) ||| (0xffff000000000000 <<< 256) : B), (0xf000f000f000f000 ||| (0xf000f000f000f000 <<< 64) ||| (0xf000f000f000f000 <<< 128) ||| (0xf000f000f000f000 <<< 192) ||| (0xf000f000f000f000 <<< 256) : B)),
  ((0xffff0000 ||| (0xffff <<< 64) ||| (0xffff00000000 <<< 128) ||| (0xffff0000 <<< 192) ||| (0xffff000000000000 <<< 256) : B), (0x241024102410241 ||| (0x241024102410241 <<< 64) ||| (0x241024102410241 <<< 128) ||| (0x241024102410241 <<< 192) ||| (0x241024102410241 <<< 256) : B)),
  ((0xffff ||| (0xffff0000 <<< 128) ||| (0xffff00000000 <<< 256) : B), (0x1482148214821482 ||| (0x1482148214821482 <<< 64) ||| (0x1482148214821482 <<< 128) ||| (0x1482148214821482 <<< 192) ||| (0x1482148214821482 <<< 256) : B)),
  ((0xffff00000000 ||| (0xffff0000 <<< 64) ||| (0xffff000000000000 <<< 128) ||| (0xffff00000000 <<< 192) : B), (0x2808280828082808 ||| (0x2808280828082808 <<< 64) ||| (0x2808280828082808 <<< 128) ||| (0x2808280828082808 <<< 192) ||| (0x2808280828082808 <<< 256) : B)),
  ((0xffff000000000000 ||| (0xffff000000000000 <<< 64) ||| (0xffff <<< 192) ||| (0xffff <<< 256) : B), (0x4110411041104110 ||| (0x4110411041104110 <<< 64) ||| (0x4110411041104110 <<< 128) ||| (0x4110411041104110 <<< 192) ||| (0x4110411041104110 <<< 256) : B)),
  (((0xffff00000000 <<< 64) ||| (0xffff <<< 128) ||| (0xffff000000000000 <<< 192) ||| (0xffff0000 <<< 256) : B), (0x8024802480248024 ||| (0x8024802480248024 <<< 64) ||| (0x8024802480248024 <<< 128) ||| (0x8024802480248024 <<< 192) ||| (0x8024802480248024 <<< 256) : B))]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem projected_data : raw.map (project pick) = projectedRaw := by decide +kernel

set_option maxRecDepth 20000 in
theorem removed3 : project pick (raw.getD 3 zero) = zero := by
  exact congrArg (fun l : List Sig => l.getD 3 zero) projected_data

set_option maxRecDepth 20000 in
theorem removed6 : project pick (raw.getD 6 zero) = zero := by
  exact congrArg (fun l : List Sig => l.getD 6 zero) projected_data

theorem two_zeros : 2 ≤ zeros (project pick) raw.toFinset := by
  have hd : raw.getD 3 zero ≠ raw.getD 6 zero := by decide +kernel
  rw [← Finset.card_pair hd]
  apply Finset.card_le_card
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (by decide +kernel), removed3⟩
  · obtain rfl := Finset.mem_singleton.mp ha
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (by decide +kernel), removed6⟩

theorem postList : ∀ z ∈ projectedRaw, z = zero ∨ z ∈ raw2 := by
  have h : projectedRaw.all (fun z => z == zero || raw2.contains z) = true := by decide +kernel
  intro z hz
  simpa using List.all_eq_true.mp h z hz


def sigLE (a b : Sig) : Bool :=
  a.1.toNat < b.1.toNat || (a.1 == b.1 && a.2.toNat <= b.2.toNat)

def mergeBy {α : Type} (le : α → α → Bool) : ℕ → List α → List α → List α
  | 0, as, bs => as ++ bs
  | _+1, [], bs => bs
  | _+1, as, [] => as
  | k+1, a::as, b::bs =>
    if le a b then a :: mergeBy le k as (b::bs) else b :: mergeBy le k (a::as) bs

def sortBy {α : Type} (le : α → α → Bool) : ℕ → List α → List α
  | 0, v => v
  | k+1, v =>
    if v.length ≤ 1 then v
    else
      let n := v.length / 2
      mergeBy le v.length (sortBy le k (v.take n)) (sortBy le k (v.drop n))

def ordered (v : List Sig) : List Sig := sortBy sigLE v.length v

def stateLE (a b : List Sig) : Bool :=
  match a, b with
  | [], _ => true
  | _::_, [] => false
  | x::xs, y::ys => if x == y then stateLE xs ys else sigLE x y

def gateSteps (k : ℕ) (v rest : List Sig) (c : B) (g a b : Sig) : List (List Sig) :=
  let base := sep false g ||| c
  let n := v.length - 2
  if !gateAvailable v g then []
  else if n = k then
    if base == top then [g::rest] else []
  else
    [[], [a], [b], [a,b]].filterMap fun h =>
      if decide (n + h.length + 1 ≤ k + 1) && (base ||| unionSep false h == top)
      then some (g::(h ++ rest)) else none

def pairSteps (k : ℕ) (v : List Sig) (c : Cov) (a b : Sig) : List (List Sig) :=
  let mask := takeTwo c (sep false a) (sep false b)
  let rest := dropped [a,b] v
  gateSteps k v rest mask (bin false a b) a b ++ gateSteps k v rest mask (bin true a b) a b

def flatPairs {α β : Type} (f : α → α → List β) : List α → List β
  | [] => []
  | a::l => l.flatMap (f a) ++ flatPairs f l

def continuations (k : ℕ) (v : List Sig) : List (List Sig) :=
  if v.length > k+2 then []
  else flatPairs (pairSteps k v (coverage false v)) v

def nextLevel (k : ℕ) (states : List (List Sig)) : List (List Sig) :=
  let next := (states.flatMap (continuations k)).map ordered
  (sortBy stateLE next.length next).eraseReps

def solveLevels : ℕ → List (List Sig) → Bool
  | 0, states => states.contains [target]
  | k+1, states => states.contains [target] || solveLevels k (nextLevel k states)


private theorem allMoves {α β : Type} (p : α → Bool) (f : α → β)
    (r : β → Bool) (l : List α) :
    (l.filterMap (fun x => if p x then some (f x) else none)).any r =
      l.any (fun x => p x && r (f x)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [h, ih]

private theorem gateSteps_any (k : ℕ) (v rest : List Sig) (c : B)
    (g a b : Sig) (r : List Sig → Bool) :
    (gateSteps k v rest c g a b).any r =
      tryGate k 0 r v rest (v.length - 2) c g [[],[a],[b],[a,b]] := by
  unfold gateSteps tryGate
  cases h : gateAvailable v g <;> by_cases ht : v.length - 2 = k
  · simp [ht]
  · simp [ht]
  · by_cases hc : sep false g ||| c == top <;> simp [ht, hc]
  · simp only [h, Bool.not_true, Bool.false_eq_true, ite_false, Nat.sub_zero, ht, Nat.lt_irrefl,
      decide_false, allMoves, Bool.true_and, Bool.and_true, Bool.and_assoc]

private theorem pairSteps_any (k : ℕ) (v : List Sig) (c : Cov) (a b : Sig)
    (r : List Sig → Bool) :
    (pairSteps k v c a b).any r = slowBinary k 0 r v c a b := by
  simp [pairSteps, gateSteps_any, slowBinary, allowedKeeps, special, List.filter_cons]

private theorem flatPairs_any {α β : Type} (f : α → α → List β) (r : β → Bool) (v : List α) :
    (flatPairs f v).any r = scanPairs (fun a b => (f a b).any r) v := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [flatPairs, scanPairs, List.any_flatMap, ih]

private theorem continuations_any (k : ℕ) (v : List Sig) (r : List Sig → Bool)
    (h : v.length ≤ k+2) :
    (continuations k v).any r = binaryMoves k 0 r v := by
  simp [continuations, not_lt_of_ge h, flatPairs_any, pairSteps_any, binaryMoves]

private theorem mem_reps_loop {α : Type} [BEq α] [LawfulBEq α]
    (x a : α) (l acc : List α) :
    x ∈ List.eraseRepsBy.loop (· == ·) a l acc ↔ x ∈ a :: (l ++ acc) := by
  induction l generalizing a acc with
  | nil => simp [List.eraseRepsBy.loop, or_comm]
  | cons b l ih =>
    by_cases h : a = b
    · subst b
      simp [List.eraseRepsBy.loop, ih]
    · have hFalse : (a == b) = false := by cases hBool : a == b <;> simp_all
      simp [List.eraseRepsBy.loop, hFalse, ih, or_comm, or_left_comm, or_assoc]

private theorem mem_reps {α : Type} [BEq α] [LawfulBEq α] (x : α) (l : List α) :
    x ∈ l.eraseReps ↔ x ∈ l := by
  cases l
  · rfl
  · simpa [List.eraseReps, List.eraseRepsBy] using mem_reps_loop x _ _ []

private theorem mergeBy_perm {α : Type} (le : α → α → Bool) (k : ℕ) (a b : List α) :
    (mergeBy le k a b).Perm (a++b) := by
  induction k generalizing a b with
  | zero => simp [mergeBy]
  | succ k ih =>
    cases a with
    | nil => simp [mergeBy]
    | cons h a =>
      cases b with
      | nil => simp [mergeBy]
      | cons j b =>
        by_cases hd : le h j
        · simpa [mergeBy, hd] using (ih a (j::b)).cons h
        · simp only [mergeBy, ite_eq_right hd]
          exact ((ih (h::a) b).cons j).trans List.perm_middle.symm

private theorem sortBy_perm {α : Type} (le : α → α → Bool) (n : ℕ) (l : List α) :
    (sortBy le n l).Perm l := by
  induction n generalizing l with
  | zero => simp [sortBy]
  | succ k ih =>
    unfold sortBy
    split
    · rfl
    · have hSplit := (ih (l.take (l.length / 2))).append (ih (l.drop (l.length / 2)))
      exact (mergeBy_perm _ _ _ _).trans (by simpa only [List.take_append_drop] using hSplit)

private theorem mem_nextLevel {k : ℕ} {states : List (List Sig)} {v w : List Sig}
    (hv : v ∈ states) (hw : w ∈ continuations k v) :
    ordered w ∈ nextLevel k states := by
  let l := (states.flatMap (continuations k)).map ordered
  have h : ordered w ∈ l := List.mem_map_of_mem (List.mem_flatMap.mpr ⟨v,hv,hw⟩)
  exact (mem_reps _ _).mpr ((sortBy_perm stateLE l.length l).mem_iff.mpr h)

theorem levels_complete {k m : ℕ} {S : Finset Sig} (live : Live m 0 S) (hle : m ≤ k)
    {states : List (List Sig)} {v : List Sig} (hv : v ∈ states) (hn : v.Nodup)
    (he : v.toFinset = S) : solveLevels k states = true := by
  induction k generalizing m S states v with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    obtain ⟨_,rfl⟩ := live
    have hperm : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hn (by simp) (by simp [he])
    simpa [solveLevels, List.perm_singleton.mp hperm] using hv
  | succ k ih =>
    cases m with
    | zero =>
      obtain ⟨_,rfl⟩ := live
      have hperm : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hn (by simp) (by simp [he])
      have hx : [target] ∈ states := List.perm_singleton.mp hperm ▸ hv
      simp [solveLevels, hx]
    | succ m =>
      have hlen := (live_size live).2
      rw [← he, List.toFinset_card_of_nodup hn] at hlen
      rcases live with ⟨u,U,a,impossible,_⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,fresh,tail⟩
      · omega
      let r := fun w : List Sig => decide (w.Nodup ∧ w.toFinset = insert (bin d a b) U)
      have hbin : binaryMoves k 0 r v = true :=
        binary_found hn he (by omega) hab fresh (by simp [special]) (by simp [special]) tail
          (fun w hN hE => by simp [r,hN,hE])
      rw [← continuations_any k v r (by omega)] at hbin
      obtain ⟨w, hw, hWr⟩ := List.any_eq_true.mp hbin
      obtain ⟨hWN,hWE⟩ := of_decide_eq_true hWr
      have hPerm : (ordered w).Perm w := sortBy_perm _ _ _
      have hFin : (ordered w).toFinset = w.toFinset := by
        ext a
        simp only [List.mem_toFinset, hPerm.mem_iff]
      have hHit := ih tail (by omega) (mem_nextLevel hv hw)
        ((hPerm.nodup_iff).mpr hWN) (hFin.trans hWE)
      simp [solveLevels, hHit]


def replayRoot (m : ℕ × ℕ × Bool × Bool × Bool) : List Sig :=
  let a := raw2.getD m.1 zero
  let b := raw2.getD m.2.1 zero
  ordered (bin m.2.2.1 a b :: ((if m.2.2.2.1 then [a] else []) ++
    (if m.2.2.2.2 then [b] else []) ++ dropped [a,b] raw2))

def rootMoves : List (ℕ × ℕ × Bool × Bool × Bool) := [
  ⟨0, 5, false, true, true⟩,
  ⟨0, 6, false, true, true⟩,
  ⟨0, 9, false, true, true⟩,
  ⟨1, 7, false, true, true⟩,
  ⟨1, 8, false, true, true⟩,
  ⟨1, 9, false, true, true⟩,
  ⟨2, 5, false, true, true⟩,
  ⟨2, 6, false, true, true⟩,
  ⟨2, 8, false, true, true⟩,
  ⟨3, 5, false, true, true⟩,
  ⟨3, 6, false, true, true⟩,
  ⟨3, 7, false, true, true⟩,
  ⟨4, 6, false, true, true⟩,
  ⟨4, 7, false, true, true⟩,
  ⟨4, 8, false, true, true⟩,
  ⟨4, 9, false, true, true⟩,
  ⟨0, 7, false, true, true⟩,
  ⟨0, 8, false, true, true⟩,
  ⟨1, 5, false, true, true⟩,
  ⟨2, 7, false, true, true⟩,
  ⟨0, 7, true, true, true⟩,
  ⟨2, 9, false, true, true⟩,
  ⟨2, 7, true, true, true⟩,
  ⟨0, 2, true, true, true⟩,
  ⟨3, 8, false, true, true⟩,
  ⟨0, 8, true, true, true⟩,
  ⟨7, 8, true, true, true⟩,
  ⟨2, 8, true, true, true⟩,
  ⟨3, 9, false, true, true⟩,
  ⟨0, 9, true, true, true⟩,
  ⟨2, 9, true, true, true⟩,
  ⟨7, 9, true, true, true⟩,
  ⟨3, 8, true, true, true⟩,
  ⟨0, 3, true, true, true⟩,
  ⟨3, 7, true, true, true⟩,
  ⟨3, 9, true, true, true⟩,
  ⟨8, 9, true, true, true⟩,
  ⟨2, 3, true, true, true⟩,
  ⟨1, 6, false, true, true⟩,
  ⟨1, 6, false, true, false⟩,
  ⟨0, 6, true, true, true⟩,
  ⟨1, 6, true, true, true⟩,
  ⟨0, 1, true, true, true⟩,
  ⟨6, 7, true, true, true⟩,
  ⟨1, 7, true, true, true⟩,
  ⟨2, 6, true, true, true⟩,
  ⟨1, 2, true, true, true⟩,
  ⟨6, 8, true, true, true⟩,
  ⟨1, 8, true, true, true⟩,
  ⟨6, 9, true, true, true⟩,
  ⟨1, 9, true, true, true⟩,
  ⟨3, 6, true, true, true⟩,
  ⟨1, 3, true, true, true⟩,
  ⟨4, 5, false, true, true⟩,
  ⟨4, 5, false, false, true⟩,
  ⟨0, 4, true, true, true⟩,
  ⟨4, 5, true, true, true⟩,
  ⟨0, 5, true, true, true⟩,
  ⟨4, 7, true, true, true⟩,
  ⟨5, 7, true, true, true⟩,
  ⟨2, 4, true, true, true⟩,
  ⟨2, 5, true, true, true⟩,
  ⟨4, 8, true, true, true⟩,
  ⟨5, 8, true, true, true⟩,
  ⟨4, 9, true, true, true⟩,
  ⟨5, 9, true, true, true⟩,
  ⟨3, 4, true, true, true⟩,
  ⟨3, 5, true, true, true⟩,
  ⟨4, 6, true, true, true⟩,
  ⟨1, 5, true, true, true⟩,
  ⟨5, 6, true, true, true⟩,
  ⟨1, 4, true, true, true⟩,
  ⟨0, 5, true, true, false⟩,
  ⟨2, 5, true, true, false⟩,
  ⟨3, 5, true, true, false⟩,
  ⟨4, 7, true, false, true⟩,
  ⟨4, 8, true, false, true⟩,
  ⟨4, 9, true, false, true⟩,
  ⟨4, 6, true, false, true⟩,
  ⟨1, 4, true, true, false⟩,
  ⟨1, 7, true, false, true⟩,
  ⟨1, 8, true, false, true⟩,
  ⟨1, 9, true, false, true⟩,
  ⟨0, 6, true, true, false⟩,
  ⟨2, 6, true, true, false⟩,
  ⟨3, 6, true, true, false⟩,
  ⟨4, 6, true, true, false⟩,
  ⟨5, 6, true, true, false⟩,
  ⟨4, 6, true, false, false⟩,
  ⟨3, 7, true, false, true⟩,
  ⟨3, 6, true, false, true⟩,
  ⟨3, 5, true, false, true⟩,
  ⟨3, 5, true, false, false⟩,
  ⟨3, 6, true, false, false⟩,
  ⟨0, 9, true, true, false⟩,
  ⟨1, 9, true, true, false⟩,
  ⟨4, 9, true, true, false⟩,
  ⟨4, 9, true, false, false⟩,
  ⟨1, 9, true, false, false⟩,
  ⟨2, 8, true, true, false⟩,
  ⟨1, 8, true, true, false⟩,
  ⟨4, 8, true, true, false⟩,
  ⟨4, 8, true, false, false⟩,
  ⟨1, 8, true, false, false⟩,
  ⟨2, 8, true, false, true⟩,
  ⟨2, 6, true, false, true⟩,
  ⟨2, 5, true, false, true⟩,
  ⟨2, 5, true, false, false⟩,
  ⟨2, 6, true, false, false⟩,
  ⟨2, 8, true, false, false⟩,
  ⟨3, 7, true, true, false⟩,
  ⟨1, 7, true, true, false⟩,
  ⟨4, 7, true, true, false⟩,
  ⟨4, 7, true, false, false⟩,
  ⟨1, 7, true, false, false⟩,
  ⟨3, 7, true, false, false⟩,
  ⟨0, 9, true, false, true⟩,
  ⟨0, 6, true, false, true⟩,
  ⟨0, 5, true, false, true⟩,
  ⟨0, 5, true, false, false⟩,
  ⟨0, 6, true, false, false⟩,
  ⟨0, 9, true, false, false⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem firstLevel : nextLevel 10 [raw2] = rootMoves.map replayRoot := by decide +kernel


theorem project_inj (pick : Bool → Fin 320 → Fin 320)
    (onto : ∀ s, Function.Surjective (pick s)) : Function.Injective (project pick) := by
  intro a b eq
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · obtain ⟨j,hj⟩ := onto true ⟨i,hi⟩
    have h := congrArg (fun c : Sig => c.1.getLsbD j.val) eq
    simpa only [project, pickBit_lsb, j.isLt, hj] using h
  · obtain ⟨j,hj⟩ := onto false ⟨i,hi⟩
    have h := congrArg (fun c : Sig => c.2.getLsbD j.val) eq
    simpa only [project, pickBit_lsb, j.isLt, hj] using h

theorem project_zero (p : Bool → Fin 320 → Fin 320) : project p zero = zero := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [project, zero, pickBit_lsb, hi, show (0 : B) = 0#320 from rfl, BitVec.getLsbD_zero]

theorem project_one (p : Bool → Fin 320 → Fin 320) : project p one = one := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [project, one, pickBit_lsb, hi, top, BitVec.getLsbD_allOnes,
      (p true ⟨i,hi⟩).isLt, (p false ⟨i,hi⟩).isLt, decide_true]

theorem live_image (τ : Sig → Sig) (inj : Function.Injective τ)
    (zeroEq : τ zero = zero) (oneEq : τ one = one) (targetEq : τ target = target)
    (binEq : ∀ d a b, τ (bin d a b) = bin d (τ a) (τ b))
    {k S} (h : Live k 0 S) : Live k 0 (S.image τ) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl⟩ := h
    simpa [targetEq] using Live.stop
  | succ k ih =>
    rcases h with ⟨u,U,a,impossible,_⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · omega
    have good (x : Sig) (hx : proper x) : proper (τ x) :=
      ⟨fun hz => hx.1 (inj (hz.trans zeroEq.symm)),
        fun ho => hx.2 (inj (ho.trans oneEq.symm))⟩
    have fresh : bin d (τ a) (τ b) ∉ (insert a (insert b U)).image τ := by
      rw [← binEq]
      rintro hm
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hm
      exact hf ((inj he) ▸ hx)
    simp only [Finset.image_insert, binEq] at fresh ⊢
    have ht := ih tail
    simp only [Finset.image_insert, binEq] at ht
    exact Live.binary (good _ ha) (good _ hb) (fun he => hab (inj he)) fresh ht

def buildRoot (v : List Sig) (m : ℕ × ℕ × Bool × Bool × Bool) : List Sig :=
  let a := v.getD m.1 zero
  let b := v.getD m.2.1 zero
  bin m.2.2.1 a b :: ((if m.2.2.2.1 then [a] else []) ++
    (if m.2.2.2.2 then [b] else []) ++ dropped [a,b] v)

private theorem g_getD_map {v : List Sig} {i : ℕ} (τ : Sig → Sig)
    (hi : i < v.length) : (v.map τ).getD i zero = τ (v.getD i zero) := by
  have hm : i < (v.map τ).length := by simpa using hi
  simp only [List.getD_eq_getElem v zero hi, List.getD_eq_getElem (v.map τ) zero hm, List.getElem_map]

private theorem dropped_image (τ : Sig → Sig) (inj : Function.Injective τ)
    (a b : Sig) (v : List Sig) :
    (dropped [a,b] v).map τ = dropped [τ a,τ b] (v.map τ) := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    have eq : ([a,b] : List Sig).contains x = ([τ a,τ b] : List Sig).contains (τ x) := by
      simp [inj.eq_iff]
    unfold dropped at ih ⊢
    simp only [List.map_cons, List.filter_cons, eq]
    split <;> simp only [List.map_cons, ih]

theorem buildRoot_map (τ : Sig → Sig) (inj : Function.Injective τ)
    (binEq : ∀ d a b, τ (bin d a b) = bin d (τ a) (τ b))
    (v : List Sig) (m : ℕ × ℕ × Bool × Bool × Bool)
    (h₁ : m.1 < v.length) (h₂ : m.2.1 < v.length) :
    (buildRoot v m).map τ = buildRoot (v.map τ) m := by
  unfold buildRoot
  rw [g_getD_map τ h₁, g_getD_map τ h₂]
  simp only [List.map_cons, binEq, List.map_append, dropped_image τ inj]
  cases m.2.2.2.1 <;> cases m.2.2.2.2 <;> rfl


def posMap : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8], [1, 0, 8, 6, 4, 7, 3, 5, 2], [0, 1, 3, 2, 4, 7, 8, 5, 6], [1, 0, 6, 8, 4, 5, 2, 7, 3], [0, 1, 5, 6, 4, 2, 3, 8, 7], [1, 0, 7, 3, 4, 8, 6, 2, 5], [0, 1, 7, 8, 4, 3, 2, 6, 5], [1, 0, 5, 2, 4, 6, 8, 3, 7], [0, 1, 6, 5, 4, 8, 7, 2, 3], [1, 0, 3, 7, 4, 2, 5, 8, 6], [0, 1, 8, 7, 4, 6, 5, 3, 2], [1, 0, 2, 5, 4, 3, 7, 6, 8]]
def negMap : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [5, 15, 2, 9, 6, 0, 4, 14, 8, 3, 13, 11, 12, 10, 7, 1], [0, 1, 2, 4, 3, 5, 9, 10, 11, 6, 7, 8, 12, 14, 13, 15], [5, 15, 2, 6, 9, 0, 3, 13, 11, 4, 14, 8, 12, 7, 10, 1], [6, 7, 8, 3, 5, 4, 0, 1, 2, 9, 10, 11, 12, 13, 15, 14], [4, 14, 8, 9, 0, 6, 5, 15, 2, 3, 13, 11, 12, 10, 1, 7], [9, 10, 11, 4, 5, 3, 0, 1, 2, 6, 7, 8, 12, 14, 15, 13], [3, 13, 11, 6, 0, 9, 5, 15, 2, 4, 14, 8, 12, 7, 1, 10], [6, 7, 8, 5, 3, 4, 9, 10, 11, 0, 1, 2, 12, 15, 13, 14], [4, 14, 8, 0, 9, 6, 3, 13, 11, 5, 15, 2, 12, 1, 10, 7], [9, 10, 11, 5, 4, 3, 6, 7, 8, 0, 1, 2, 12, 15, 14, 13], [3, 13, 11, 0, 6, 9, 4, 14, 8, 5, 15, 2, 12, 1, 7, 10]]
def wireMap : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [9, 5, 8, 7, 6, 1, 4, 3, 2, 0], [0, 1, 3, 2, 4, 5, 6, 8, 7, 9], [9, 5, 7, 8, 6, 1, 4, 2, 3, 0], [2, 1, 0, 3, 4, 5, 6, 7, 9, 8], [8, 5, 9, 7, 6, 1, 4, 3, 0, 2], [2, 1, 3, 0, 4, 5, 6, 9, 7, 8], [8, 5, 7, 9, 6, 1, 4, 0, 3, 2], [3, 1, 0, 2, 4, 5, 6, 8, 9, 7], [7, 5, 9, 8, 6, 1, 4, 2, 0, 3], [3, 1, 2, 0, 4, 5, 6, 9, 8, 7], [7, 5, 8, 9, 6, 1, 4, 0, 2, 3]]
def inverse : List ℕ := [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]
def orbitIx : List ℕ := [0, 0, 0, 7, 5, 1, 4, 4, 4, 6, 6, 6, 0, 7, 5, 1, 0, 2, 0, 4, 0, 3, 4, 0, 5, 2, 9, 4, 1, 0, 3, 3, 5, 2, 6, 1, 1, 8, 0, 0, 0, 0, 0, 7, 7, 4, 4, 5, 5, 1, 1, 6, 6, 1, 1, 0, 1, 0, 7, 7, 4, 4, 5, 5, 1, 1, 6, 6, 0, 0, 1, 0, 0, 4, 6, 7, 5, 1, 0, 0, 7, 5, 1, 0, 4, 6, 1, 1, 0, 6, 6, 6, 6, 6, 1, 1, 1, 1, 1, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 7, 6, 0, 0, 0, 0, 0, 0]
def orbitRep : List ℕ := [3, 8, 15, 3, 3, 3, 3, 8, 15, 3, 8, 15, 26, 8, 8, 8, 13, 13, 21, 13, 14, 13, 14, 1, 13, 14, 1, 18, 13, 18, 14, 1, 14, 1, 18, 14, 1, 1, 24, 23, 12, 25, 0, 2, 7, 12, 0, 2, 7, 2, 7, 12, 0, 24, 23, 2, 25, 7, 12, 0, 2, 7, 12, 0, 12, 0, 2, 7, 29, 22, 20, 20, 6, 6, 6, 11, 11, 11, 28, 19, 6, 6, 6, 11, 11, 11, 28, 19, 27, 17, 10, 5, 4, 9, 17, 5, 10, 9, 4, 17, 5, 10, 9, 4, 17, 10, 5, 4, 9, 16, 17, 5, 10, 9, 4, 16, 17, 10, 5, 4, 9, 16]
def reps : List (ℕ × ℕ × Bool × Bool × Bool) := [
  ⟨0, 1, true, true, true⟩,
  ⟨0, 2, true, true, true⟩,
  ⟨0, 4, true, true, true⟩,
  ⟨0, 5, false, true, true⟩,
  ⟨0, 5, true, false, false⟩,
  ⟨0, 5, true, false, true⟩,
  ⟨0, 5, true, true, false⟩,
  ⟨0, 5, true, true, true⟩,
  ⟨0, 6, false, true, true⟩,
  ⟨0, 6, true, false, false⟩,
  ⟨0, 6, true, false, true⟩,
  ⟨0, 6, true, true, false⟩,
  ⟨0, 6, true, true, true⟩,
  ⟨0, 7, false, true, true⟩,
  ⟨0, 7, true, true, true⟩,
  ⟨0, 9, false, true, true⟩,
  ⟨0, 9, true, false, false⟩,
  ⟨0, 9, true, false, true⟩,
  ⟨0, 9, true, true, true⟩,
  ⟨1, 4, true, true, false⟩,
  ⟨1, 4, true, true, true⟩,
  ⟨1, 5, false, true, true⟩,
  ⟨1, 5, true, true, true⟩,
  ⟨1, 6, false, true, false⟩,
  ⟨1, 6, false, true, true⟩,
  ⟨1, 6, true, true, true⟩,
  ⟨4, 6, false, true, true⟩,
  ⟨4, 6, true, false, false⟩,
  ⟨4, 6, true, false, true⟩,
  ⟨4, 6, true, true, true⟩]

def permSample (g : Fin 12) (i : Fin 320) : Fin 320 :=
  Fin.ofNat 320 (144 * (i.val / 144) +
    16 * ((posMap.getD g.val []).getD (i.val / 16 % 9) 0) +
    (negMap.getD g.val []).getD (i.val % 16) 0)

def symImage (g : Fin 12) : Sig → Sig := project fun _ => permSample g

def permRaw (g : Fin 12) : List Sig :=
  (wireMap.getD g.val []).map fun j => raw2.getD j zero

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem inv0 : ∀ i : Fin 320, permSample 0 (permSample 0 i) = i := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rawMap0 : raw2.map (symImage 0) = permRaw 0 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem inv1 : ∀ i : Fin 320, permSample 1 (permSample 1 i) = i := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rawMap1 : raw2.map (symImage 1) = permRaw 1 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem inv2 : ∀ i : Fin 320, permSample 2 (permSample 2 i) = i := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rawMap2 : raw2.map (symImage 2) = permRaw 2 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem inv3 : ∀ i : Fin 320, permSample 3 (permSample 3 i) = i := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rawMap3 : raw2.map (symImage 3) = permRaw 3 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem inv4 : ∀ i : Fin 320, permSample 4 (permSample 4 i) = i := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rawMap4 : raw2.map (symImage 4) = permRaw 4 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem inv5 : ∀ i : Fin 320, permSample 5 (permSample 5 i) = i := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rawMap5 : raw2.map (symImage 5) = permRaw 5 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem inv6 : ∀ i : Fin 320, permSample 6 (permSample 8 i) = i := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rawMap6 : raw2.map (symImage 6) = permRaw 6 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem inv7 : ∀ i : Fin 320, permSample 7 (permSample 9 i) = i := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rawMap7 : raw2.map (symImage 7) = permRaw 7 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem inv8 : ∀ i : Fin 320, permSample 8 (permSample 6 i) = i := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rawMap8 : raw2.map (symImage 8) = permRaw 8 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem inv9 : ∀ i : Fin 320, permSample 9 (permSample 7 i) = i := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rawMap9 : raw2.map (symImage 9) = permRaw 9 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem inv10 : ∀ i : Fin 320, permSample 10 (permSample 10 i) = i := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rawMap10 : raw2.map (symImage 10) = permRaw 10 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem inv11 : ∀ i : Fin 320, permSample 11 (permSample 11 i) = i := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rawMap11 : raw2.map (symImage 11) = permRaw 11 := by
  decide +kernel

theorem permSample_onto (g : Fin 12) : Function.Surjective (permSample g) := by
  intro i
  fin_cases g
  · exact ⟨permSample 0 i, inv0 i⟩
  · exact ⟨permSample 1 i, inv1 i⟩
  · exact ⟨permSample 2 i, inv2 i⟩
  · exact ⟨permSample 3 i, inv3 i⟩
  · exact ⟨permSample 4 i, inv4 i⟩
  · exact ⟨permSample 5 i, inv5 i⟩
  · exact ⟨permSample 8 i, inv6 i⟩
  · exact ⟨permSample 9 i, inv7 i⟩
  · exact ⟨permSample 6 i, inv8 i⟩
  · exact ⟨permSample 7 i, inv9 i⟩
  · exact ⟨permSample 10 i, inv10 i⟩
  · exact ⟨permSample 11 i, inv11 i⟩

theorem permRaw_image (g : Fin 12) : raw2.map (symImage g) = permRaw g := by
  fin_cases g
  · exact rawMap0
  · exact rawMap1
  · exact rawMap2
  · exact rawMap3
  · exact rawMap4
  · exact rawMap5
  · exact rawMap6
  · exact rawMap7
  · exact rawMap8
  · exact rawMap9
  · exact rawMap10
  · exact rawMap11

def rootAt (i : Fin 122) := rootMoves.getD i.val (0,0,false,false,false)
def repAt (i : ℕ) := reps.getD i (0,0,false,false,false)
def orbitAt (i : Fin 122) : Fin 12 := Fin.ofNat 12 (orbitIx.getD i.val 0)
def reprAt (i : Fin 122) : ℕ := orbitRep.getD i.val 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem orbit_checked : ∀ i : Fin 122,
    (rootAt i).1 < raw2.length ∧ (rootAt i).2.1 < raw2.length ∧
      reprAt i < reps.length ∧
      (buildRoot (permRaw (orbitAt i)) (rootAt i)).toFinset =
        (replayRoot (repAt (reprAt i))).toFinset := by
  decide +kernel

theorem roots_have_rep (i : Fin 122) {n : ℕ}
    (h : Live n 0 (replayRoot (rootAt i)).toFinset) :
    Live n 0 (replayRoot (repAt (reprAt i))).toFinset := by
  let g := orbitAt i
  let τ := symImage g
  have inj := project_inj (fun _ => permSample g) (fun _ => permSample_onto g)
  have he := orbit_checked i
  have hl := live_image τ inj (project_zero _) (project_one _) (project_target _) (project_bin _) h
  have form : (replayRoot (rootAt i)).toFinset = (buildRoot raw2 (rootAt i)).toFinset := by
    have hp : (replayRoot (rootAt i)).Perm (buildRoot raw2 (rootAt i)) := sortBy_perm _ _ _
    ext s
    simp only [List.mem_toFinset, hp.mem_iff]
  have eq : ((buildRoot raw2 (rootAt i)).toFinset).image τ =
      (buildRoot (raw2.map τ) (rootAt i)).toFinset := by
    rw [← buildRoot_map τ inj (project_bin _) raw2 (rootAt i) he.1 he.2.1]
    ext s
    simp only [List.mem_toFinset, Finset.mem_image, List.mem_map]
  rw [form, eq, permRaw_image g, he.2.2.2] at hl
  exact hl


def NoLive (k : ℕ) (v : List Sig) : Prop :=
  ∀ n ≤ k, ¬ Live n 0 v.toFinset

theorem rejectLeaf {k : ℕ} {v : List Sig} (hn : v.Nodup) (h : solveLevels k [v] = false) :
    NoLive k v := by
  intro n hn' hlive
  have hit := levels_complete hlive hn' (List.mem_singleton_self v) hn rfl
  rw [h] at hit
  contradiction

theorem chooseChild {k m : ℕ} {v : List Sig} (hn : v.Nodup)
    (hl : Live (m+1) 0 v.toFinset) (hle : m ≤ k) :
    ∃ w ∈ nextLevel k [v], w.Nodup ∧ Live m 0 w.toFinset := by
  have hlen := (live_size hl).2
  rw [List.toFinset_card_of_nodup hn] at hlen
  rcases hl with ⟨u,U,a,impossible,_⟩ | ⟨U,a,b,d,he,ha,hb,hab,fresh,tail⟩
  · omega
  let r := fun w : List Sig => decide (w.Nodup ∧ w.toFinset = insert (bin d a b) U)
  have hbin : binaryMoves k 0 r v = true :=
    binary_found hn he hle hab fresh (by simp [special]) (by simp [special]) tail
      (fun w hN hE => by simp [r,hN,hE])
  rw [← continuations_any k v r (by omega)] at hbin
  obtain ⟨w, hw, hWr⟩ := List.any_eq_true.mp hbin
  obtain ⟨hWN,hWE⟩ := of_decide_eq_true hWr
  have hp : (ordered w).Perm w := sortBy_perm _ _ _
  have hs : (ordered w).toFinset = w.toFinset := by
    ext a
    simp only [List.mem_toFinset, hp.mem_iff]
  exact ⟨ordered w, mem_nextLevel (List.mem_singleton_self v) hw,
    hp.nodup_iff.mpr hWN, (hs.trans hWE).symm ▸ tail⟩

theorem rejectBranches {k : ℕ} {v : List Sig} (hn : v.Nodup) (hnt : v ≠ [target])
    (h : ∀ w ∈ nextLevel k [v], NoLive k w) : NoLive (k+1) v := by
  intro n hn' live
  cases n with
  | zero =>
    obtain ⟨_,he⟩ := live
    have hp : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hn (by simp) (by simp [he])
    exact hnt (List.perm_singleton.mp hp)
  | succ m =>
    obtain ⟨w, hw, _, hlive⟩ := chooseChild (k := k) hn live (by omega)
    exact h w hw m (by omega) hlive


def collapsed (τ : Sig → Sig) (S : Finset Sig) (z : Sig) : Prop :=
  τ z ∈ S.image τ ∨ ¬proper (τ z)

def saved (τ : Sig → Sig) (S : Finset Sig) (z : Sig) : ℕ :=
  @ite ℕ (collapsed τ S z) (by unfold collapsed proper; infer_instance) 1 0

def TightRun (τ : Sig → Sig) : ℕ → Finset Sig → Prop
  | 0, S => S = {target}
  | k+1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Bool),
    S = insert a (insert b U) ∧ proper a ∧ proper b ∧ a ≠ b ∧
    bin d a b ∉ S ∧
    zeros τ (insert (bin d a b) U) + saved τ S (bin d a b) ≤ zeros τ S ∧
    TightRun τ k (insert (bin d a b) U)

theorem tight_to_live {τ : Sig → Sig} {k S} (h : TightRun τ k S) : Live k 0 S := by
  induction k generalizing S with
  | zero =>
    change S = {target} at h
    exact h.symm ▸ Live.stop
  | succ k ih =>
    obtain ⟨U,a,b,d,rfl,ha,hb,hab,hf,_,ht⟩ := h
    exact Live.binary ha hb hab hf (ih ht)

private theorem collapse_zero (τ : Sig → Sig)
    (binEq : ∀ d a b, τ (bin d a b) = bin d (τ a) (τ b))
    (d : Bool) (a b : Sig) (U : Finset Sig) (hz : τ a = zero ∨ τ b = zero) :
    collapsed τ (insert a (insert b U)) (bin d a b) := by
  unfold collapsed
  rw [binEq]
  rcases hz with h | h
  · rw [h, bin_comm]
    cases d
    · rw [(bin_laws (τ b)).2.2.1]
      exact Or.inr (fun p => p.1 rfl)
    · rw [(bin_laws (τ b)).2.1]
      exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  · rw [h]
    cases d
    · rw [(bin_laws (τ a)).2.2.1]
      exact Or.inr (fun p => p.1 rfl)
    · rw [(bin_laws (τ a)).2.1]
      exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))

private theorem count_saved (τ : Sig → Sig)
    (binEq : ∀ d a b, τ (bin d a b) = bin d (τ a) (τ b))
    (d : Bool) (a b : Sig) (U : Finset Sig) (fresh : bin d a b ∉ U) :
    zeros τ (insert a (insert b U)) ≤
      zeros τ (insert (bin d a b) U) + saved τ (insert a (insert b U)) (bin d a b) := by
  have h := projected_zeros binEq d a b U fresh
  by_cases hz : τ a = zero ∨ τ b = zero
  · simpa only [saved, ite_eq_left (collapse_zero τ binEq d a b U hz), ite_eq_left hz] using h
  · rw [ite_eq_right hz, Nat.add_zero] at h
    omega

private theorem lift_projected_step (τ : Sig → Sig)
    (binEq : ∀ d a b, τ (bin d a b) = bin d (τ a) (τ b))
    (d : Bool) (a b : Sig) (U : Finset Sig)
    {l T} (h : Live l 0 T) (sub : T ⊆ (insert (bin d a b) U).image τ) :
    ∃ l' T', l' + saved τ (insert a (insert b U)) (bin d a b) ≤ l+1 ∧
      Live l' 0 T' ∧ T' ⊆ (insert a (insert b U)).image τ := by
  let w := ((insert a (insert b U)).image τ).toList
  let z := bin d a b
  have ha : τ a ∈ w := Finset.mem_toList.mpr (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
  have hb : τ b ∈ w := Finset.mem_toList.mpr (Finset.mem_image_of_mem _
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hs : ∀ s ∈ T, s ∈ w ++ [τ z] := by
    intro s ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (sub ht)
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact List.mem_append_left _ (Finset.mem_toList.mpr (Finset.mem_image_of_mem _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))))
  by_cases hc : collapsed τ (insert a (insert b U)) z
  · refine ⟨l,T,?_,h,?_⟩
    · rw [saved, ite_eq_left hc]
    · intro s hS
      rcases List.mem_append.mp (hs s hS) with hp | hp
      · exact Finset.mem_toList.mp hp
      · obtain rfl := List.mem_singleton.mp hp
        exact hc.resolve_right (fun nh => nh (live_proper h _ hS))
  · have rep : represented w (τ z) ∨ witness false w (τ z) := by
      change represented w (τ (bin d a b)) ∨ witness false w (τ (bin d a b))
      rw [binEq]
      exact bin_rep d (Or.inl ha) (Or.inl hb)
    obtain ⟨l',u,T',hk,hu,hl,hT⟩ := pull_gate h rep hs
    have eq : u = 0 := by simpa using hu
    subst u
    refine ⟨l',T',?_,hl, fun _ hs => Finset.mem_toList.mp (hT _ hs)⟩
    change l' + saved τ (insert a (insert b U)) z ≤ l+1
    rw [saved, ite_eq_right hc, Nat.add_zero]
    exact hk

theorem tight_or_short (τ : Sig → Sig) (τtarget : τ target = target)
    (τbin : ∀ d a b, τ (bin d a b) = bin d (τ a) (τ b))
    {k S} (h : Live k 0 S) :
    TightRun τ k S ∨ ∃ l T, l + zeros τ S + 1 ≤ k ∧ Live l 0 T ∧ T ⊆ S.image τ := by
  induction k generalizing S with
  | zero => exact Or.inl h.2
  | succ k ih =>
    rcases h with ⟨u,U,a,impossible,_⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · omega
    have hr := count_saved τ τbin d a b U
      (fun hh => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hh)))
    rcases ih tail with tight | ⟨l,T,hlt,hL,hSub⟩
    · by_cases hv : zeros τ (insert (bin d a b) U) + saved τ (insert a (insert b U)) (bin d a b)
          ≤ zeros τ (insert a (insert b U))
      · exact Or.inl ⟨U,a,b,d,rfl,ha,hb,hab,hf,hv,tight⟩
      · obtain ⟨l,T,hl,hL,hSub⟩ := project_live τ τtarget τbin tail
        obtain ⟨l',T',hk,hLive,hS⟩ := lift_projected_step τ τbin d a b U hL hSub
        exact Or.inr ⟨l',T',by omega,hLive,hS⟩
    · obtain ⟨l',T',hk,hLive,hS⟩ := lift_projected_step τ τbin d a b U hL hSub
      exact Or.inr ⟨l',T',by omega,hLive,hS⟩


def crownPick (side : Bool) (i : Fin 320) : Fin 320 :=
  Fin.ofNat 320 (if side then ([32, 48, 80, 96, 112, 128] : List ℕ).getD ((i.val / 3) % 6) 0
    else ([2, 8, 11] : List ℕ).getD (i.val % 3) 0)

def crownMask : Sig := ((0x1000100000000 ||| (0x1000100010000 <<< 64) ||| (0x1 <<< 128) : B), (0x904 : B))
def crop (a : Sig) : Sig := (a.1 &&& crownMask.1, a.2 &&& crownMask.2)
def mappedCrown : List Sig := [
  ((0xfc003f000fc003f ||| (0xc003f000fc003f00 <<< 64) ||| (0x3f000fc003f000f <<< 128) ||| (0xf000fc003f000fc0 <<< 192) ||| (0xfc003f000fc003 <<< 256) : B), (0x9249249249249249 ||| (0x4924924924924924 <<< 64) ||| (0x2492492492492492 <<< 128) ||| (0x9249249249249249 <<< 192) ||| (0x4924924924924924 <<< 256) : B)),
  zero,
  ((0xf000fc003f000fc0 ||| (0xfc003f000fc003 <<< 64) ||| (0xfc003f000fc003f0 <<< 128) ||| (0x3f000fc003f000 <<< 192) ||| (0x3f000fc003f000fc <<< 256) : B), (0x2492492492492492 ||| (0x9249249249249249 <<< 64) ||| (0x4924924924924924 <<< 128) ||| (0x2492492492492492 <<< 192) ||| (0x9249249249249249 <<< 256) : B)),
  ((0x3f000fc003f000 ||| (0x3f000fc003f000fc <<< 64) ||| (0xfc003f000fc00 <<< 128) ||| (0xfc003f000fc003f <<< 192) ||| (0xc003f000fc003f00 <<< 256) : B), (0x4924924924924924 ||| (0x2492492492492492 <<< 64) ||| (0x9249249249249249 <<< 128) ||| (0x4924924924924924 <<< 192) ||| (0x2492492492492492 <<< 256) : B)),
  zero,
  zero,
  zero,
  ((0x71c01c70071c01c7 ||| (0xc01c70071c01c700 <<< 64) ||| (0x1c70071c01c70071 <<< 128) ||| (0x70071c01c70071c0 <<< 192) ||| (0x71c01c70071c01c <<< 256) : B), (0x4924924924924924 ||| (0x2492492492492492 <<< 64) ||| (0x9249249249249249 <<< 128) ||| (0x4924924924924924 <<< 192) ||| (0x2492492492492492 <<< 256) : B)),
  ((0xe070381c0e07038 ||| (0x70381c0e070381c <<< 64) ||| (0x381c0e070381c0e <<< 128) ||| (0x81c0e070381c0e07 <<< 192) ||| (0xc0e070381c0e0703 <<< 256) : B), (0x2492492492492492 ||| (0x9249249249249249 <<< 64) ||| (0x4924924924924924 <<< 128) ||| (0x2492492492492492 <<< 192) ||| (0x9249249249249249 <<< 256) : B)),
  ((0x8038e00e38038e00 ||| (0x38e00e38038e00e3 <<< 64) ||| (0xe00e38038e00e380 <<< 128) ||| (0xe38038e00e38038 <<< 192) ||| (0x38038e00e38038e0 <<< 256) : B), (0x9249249249249249 ||| (0x4924924924924924 <<< 64) ||| (0x2492492492492492 <<< 128) ||| (0x9249249249249249 <<< 192) ||| (0x4924924924924924 <<< 256) : B))]
def crownRaw : List Sig := [
  ((0xfc003f000fc003f ||| (0xc003f000fc003f00 <<< 64) ||| (0x3f000fc003f000f <<< 128) ||| (0xf000fc003f000fc0 <<< 192) ||| (0xfc003f000fc003 <<< 256) : B), (0x9249249249249249 ||| (0x4924924924924924 <<< 64) ||| (0x2492492492492492 <<< 128) ||| (0x9249249249249249 <<< 192) ||| (0x4924924924924924 <<< 256) : B)),
  ((0xf000fc003f000fc0 ||| (0xfc003f000fc003 <<< 64) ||| (0xfc003f000fc003f0 <<< 128) ||| (0x3f000fc003f000 <<< 192) ||| (0x3f000fc003f000fc <<< 256) : B), (0x2492492492492492 ||| (0x9249249249249249 <<< 64) ||| (0x4924924924924924 <<< 128) ||| (0x2492492492492492 <<< 192) ||| (0x9249249249249249 <<< 256) : B)),
  ((0x3f000fc003f000 ||| (0x3f000fc003f000fc <<< 64) ||| (0xfc003f000fc00 <<< 128) ||| (0xfc003f000fc003f <<< 192) ||| (0xc003f000fc003f00 <<< 256) : B), (0x4924924924924924 ||| (0x2492492492492492 <<< 64) ||| (0x9249249249249249 <<< 128) ||| (0x4924924924924924 <<< 192) ||| (0x2492492492492492 <<< 256) : B)),
  ((0x71c01c70071c01c7 ||| (0xc01c70071c01c700 <<< 64) ||| (0x1c70071c01c70071 <<< 128) ||| (0x70071c01c70071c0 <<< 192) ||| (0x71c01c70071c01c <<< 256) : B), (0x4924924924924924 ||| (0x2492492492492492 <<< 64) ||| (0x9249249249249249 <<< 128) ||| (0x4924924924924924 <<< 192) ||| (0x2492492492492492 <<< 256) : B)),
  ((0xe070381c0e07038 ||| (0x70381c0e070381c <<< 64) ||| (0x381c0e070381c0e <<< 128) ||| (0x81c0e070381c0e07 <<< 192) ||| (0xc0e070381c0e0703 <<< 256) : B), (0x2492492492492492 ||| (0x9249249249249249 <<< 64) ||| (0x4924924924924924 <<< 128) ||| (0x2492492492492492 <<< 192) ||| (0x9249249249249249 <<< 256) : B)),
  ((0x8038e00e38038e00 ||| (0x38e00e38038e00e3 <<< 64) ||| (0xe00e38038e00e380 <<< 128) ||| (0xe38038e00e38038 <<< 192) ||| (0x38038e00e38038e0 <<< 256) : B), (0x9249249249249249 ||| (0x4924924924924924 <<< 64) ||| (0x2492492492492492 <<< 128) ||| (0x9249249249249249 <<< 192) ||| (0x4924924924924924 <<< 256) : B))]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem crown_data : raw2.map (project crownPick) = mappedCrown := by decide +kernel

theorem firstCrownCheck : solveLevels 6 [crownRaw] = false := by decide +kernel


private theorem all_bits {a b : Sig}
    (h : ∀ s i, bit s i a = bit s i b) : a = b := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact h true ⟨i,hi⟩
  · exact h false ⟨i,hi⟩

private theorem project_bit (p : Bool → Fin 320 → Fin 320) (s : Bool)
    (i : Fin 320) (a : Sig) : bit s i (project p a) = bit s (p s i) a := by
  cases s <;> simp only [bit, project, Bool.false_eq_true, ite_false, ite_true, pickBit_lsb, i.isLt]

private theorem crop_bit (s : Bool) (i : Fin 320) (a : Sig) :
    bit s i (crop a) = (bit s i a && bit s i crownMask) := by
  cases s <;> simp only [bit, crop, Bool.false_eq_true, ite_false, ite_true, BitVec.getLsbD_and]

set_option maxRecDepth 20000 in
theorem selected_bit : ∀ s i, bit s (crownPick s i) crownMask = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem selected_inverse :
    ∀ s i, bit s i crownMask = true → ∃ j, crownPick s j = i := by
  decide +kernel

theorem projection_eq_crop (a b : Sig) : project crownPick a = project crownPick b ↔ crop a = crop b := by
  constructor
  · intro h
    apply all_bits
    intro s i
    rw [crop_bit, crop_bit]
    cases hMask : bit s i crownMask
    · simp
    · obtain ⟨j,hj⟩ := selected_inverse s i hMask
      have hh := congrArg (bit s j) h
      rw [project_bit, project_bit, hj] at hh
      simpa using hh
  · intro h
    apply all_bits
    intro s i
    have hh := congrArg (bit s (crownPick s i)) h
    rw [crop_bit, crop_bit, selected_bit] at hh
    simpa only [project_bit, Bool.and_true] using hh

private theorem crown_zero (a : Sig) : crop a = crop zero ↔ project crownPick a = zero := by
  rw [← projection_eq_crop, project_zero]

private theorem crown_one (a : Sig) : crop a = crop one ↔ project crownPick a = one := by
  rw [← projection_eq_crop, project_one]

def countZeros (v : List Sig) : ℕ := (v.filter fun a => crop a == crop zero).length

def knownCrop (v : List Sig) (z : Sig) : Bool :=
  (v.any fun a => crop a == crop z) || (crop z == crop zero) || (crop z == crop one)

def savesGate (v w : List Sig) : Bool := w.any fun z => !(v.contains z) && knownCrop v z

def permitted (v w : List Sig) : Bool :=
  decide (countZeros w + (savesGate v w).toNat ≤ countZeros v)

theorem zeros_match {v : List Sig} (hn : v.Nodup) : countZeros v = zeros (project crownPick) v.toFinset := by
  have eq : (v.filter fun a => crop a == crop zero).toFinset =
      v.toFinset.filter (fun a => project crownPick a = zero) := by
    ext a
    simp [crown_zero]
  unfold countZeros zeros
  rw [← eq, List.toFinset_card_of_nodup (hn.filter _)]

theorem known_match (v : List Sig) (z : Sig) :
    knownCrop v z = true ↔ collapsed (project crownPick) v.toFinset z := by
  unfold knownCrop collapsed proper
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, ← projection_eq_crop,
    project_zero, project_one, Finset.mem_image, List.mem_toFinset, not_and_or, not_ne_iff, or_assoc]

theorem saves_match {v w : List Sig} {U : Finset Sig} {z : Sig}
    (hW : w.toFinset = insert z U) (fresh : z ∉ v.toFinset) (hU : U ⊆ v.toFinset) :
    (savesGate v w).toNat = saved (project crownPick) v.toFinset z := by
  have x : savesGate v w = true ↔ collapsed (project crownPick) v.toFinset z := by
    unfold savesGate
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x,hx,ht⟩
      obtain ⟨hNot,hKnown⟩ := Bool.and_eq_true_iff.mp ht
      have hnv : x ∉ v := by simpa using hNot
      have hxW : x ∈ insert z U := hW ▸ List.mem_toFinset.mpr hx
      rcases Finset.mem_insert.mp hxW with rfl | hu
      · exact (known_match v x).mp hKnown
      · exact False.elim (hnv (List.mem_toFinset.mp (hU hu)))
    · intro hc
      have hz : z ∈ w := List.mem_toFinset.mp (hW.symm ▸ Finset.mem_insert_self _ _)
      have hn : z ∉ v := fun hm => fresh (List.mem_toFinset.mpr hm)
      refine ⟨z,hz,?_⟩
      simp [hn, (known_match v z).mpr hc]
  unfold saved
  cases h : savesGate v w <;> simp [h] at x ⊢
  · simp [x]
  · simp [x]

theorem crown_min {l S} (h : Live l 0 S) (hSub : S ⊆ raw2.toFinset.image (project crownPick)) : 7 ≤ l := by
  have listSub : ∀ a ∈ S, a ∈ crownRaw := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hSub ha)
    have hm : project crownPick v ∈ mappedCrown := by
      rw [← crown_data]
      exact List.mem_map_of_mem (List.mem_toFinset.mp hv)
    have check : mappedCrown.all (fun a => a == zero || crownRaw.contains a) = true := by decide +kernel
    have guess : project crownPick v = zero ∨ project crownPick v ∈ crownRaw := by
      simpa using List.all_eq_true.mp check _ hm
    exact guess.resolve_left (live_proper h _ ha).1
  have eq := necessaryMonotone crownRaw (by decide +kernel) h listSub
  have no := rejectLeaf (by decide +kernel) firstCrownCheck
  by_contra! hsmall
  exact no l (by omega) (eq.symm ▸ h)

theorem crown_zeros : 4 ≤ zeros (project crownPick) raw2.toFinset := by decide +kernel

theorem tight_required {k} (hk : k ≤ 11) (h : Live k 0 raw2.toFinset) :
    TightRun (project crownPick) k raw2.toFinset := by
  rcases tight_or_short (project crownPick) (project_target _) (project_bin _) h with good | ⟨l,S,hS,live,subset⟩
  · exact good
  · have hc := crown_min live subset
    have hz := crown_zeros
    omega


private theorem new_gate_head (k : ℕ) (v rest : List Sig) (c : B) (g a b : Sig)
    {w : List Sig} (hw : w ∈ gateSteps k v rest c g a b) :
    ∃ tail, w = g :: tail ∧ g ∉ v := by
  have hg : gateAvailable v g = true := by
    by_contra ht
    have hf := Bool.eq_false_of_not_eq_true ht
    simp [gateSteps, hf] at hw
  have fresh : g ∉ v := by
    rw [gateAvailable] at hg
    have hn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).1).1
    simpa using hn
  unfold gateSteps at hw
  simp only [hg, Bool.not_true, Bool.false_eq_true, ite_false] at hw
  split at hw
  · split at hw
    · obtain rfl := List.mem_singleton.mp hw
      exact ⟨rest,rfl,fresh⟩
    · simp at hw
  · obtain ⟨keep,_,ht⟩ := List.mem_filterMap.mp hw
    split at ht
    · have he := Option.some.inj ht
      exact ⟨keep ++ rest,he.symm,fresh⟩
    · cases ht

private theorem flatPairs_hits {α β : Type} (f : α → α → List β) (l : List α)
    {z : β} (hz : z ∈ flatPairs f l) : ∃ a b, z ∈ f a b := by
  induction l with
  | nil => simp [flatPairs] at hz
  | cons h t ih =>
    rw [flatPairs] at hz
    rcases List.mem_append.mp hz with hx | hx
    · obtain ⟨b,_,hZ⟩ := List.mem_flatMap.mp hx
      exact ⟨h,b,hZ⟩
    · exact ih hx

theorem continuation_head {k : ℕ} {v w : List Sig} (h : w ∈ continuations k v) :
    ∃ z t, w = z :: t ∧ z ∉ v := by
  unfold continuations at h
  split at h
  · simp at h
  · obtain ⟨a,b,hm⟩ := flatPairs_hits _ _ h
    unfold pairSteps at hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨t,ht,hf⟩ := new_gate_head _ _ _ _ _ _ _ hm
      exact ⟨_,t,ht,hf⟩
    · obtain ⟨t,ht,hf⟩ := new_gate_head _ _ _ _ _ _ _ hm
      exact ⟨_,t,ht,hf⟩

def fastPermitted (v w : List Sig) : Bool :=
  decide (countZeros w + (knownCrop v (w.headD zero)).toNat ≤ countZeros v)

theorem continuation_head_eq {k : ℕ} {v w : List Sig} {U : Finset Sig} {z : Sig}
    (hw : w ∈ continuations k v) (he : w.toFinset = insert z U) (hU : U ⊆ v.toFinset) :
    w.headD zero = z := by
  obtain ⟨g,t,rfl,hf⟩ := continuation_head hw
  have hg : g ∈ insert z U := he ▸ List.mem_toFinset.mpr (List.mem_cons_self ..)
  rcases Finset.mem_insert.mp hg with eq | hu
  · exact eq
  · exact False.elim (hf (List.mem_toFinset.mp (hU hu)))

private theorem new_saved_eq (v : List Sig) (z : Sig) :
    (knownCrop v z).toNat = saved (project crownPick) v.toFinset z := by
  have h := known_match v z
  unfold saved
  cases ht : knownCrop v z <;> simp [ht] at h ⊢ <;> simp [h]


def tightNext (k : ℕ) (states : List (List Sig)) : List (List Sig) :=
  let next := (states.flatMap fun v => (continuations k v).filter (fastPermitted v)).map ordered
  (sortBy stateLE next.length next).eraseReps

def solveTight : ℕ → List (List Sig) → Bool
  | 0, states => states.contains [target]
  | k+1, states => states.contains [target] || solveTight k (tightNext k states)

theorem chooseTight {k m : ℕ} {states : List (List Sig)} {v : List Sig} (hv : v ∈ states)
    (hn : v.Nodup) (hl : TightRun (project crownPick) (m+1) v.toFinset) (hle : m ≤ k) :
    ∃ w ∈ tightNext k states, w.Nodup ∧ TightRun (project crownPick) m w.toFinset := by
  have hlen := (live_size (tight_to_live hl)).2
  rw [List.toFinset_card_of_nodup hn] at hlen
  obtain ⟨U,a,b,d,he,ha,hb,hab,fresh,ht,tight⟩ := hl
  let r := fun w : List Sig => decide (w.Nodup ∧ w.toFinset = insert (bin d a b) U)
  have hbin : binaryMoves k 0 r v = true :=
    binary_found hn he hle hab (he ▸ fresh) (by simp [special]) (by simp [special]) (tight_to_live tight)
      (fun w hN hE => by simp [r,hN,hE])
  rw [← continuations_any k v r (by omega)] at hbin
  obtain ⟨w, hw, hWr⟩ := List.any_eq_true.mp hbin
  obtain ⟨hWN,hWE⟩ := of_decide_eq_true hWr
  have hU : U ⊆ v.toFinset := by
    rw [he]
    exact fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have pass : fastPermitted v w = true := by
    rw [fastPermitted, decide_eq_true_eq, zeros_match hn, zeros_match hWN,
      continuation_head_eq hw hWE hU, new_saved_eq, hWE]
    exact ht
  let l := (states.flatMap fun v => (continuations k v).filter (fastPermitted v)).map ordered
  have hit : ordered w ∈ l := List.mem_map_of_mem
    (List.mem_flatMap.mpr ⟨v,hv,List.mem_filter.mpr ⟨hw,pass⟩⟩)
  have hs : ordered w ∈ tightNext k states :=
    (mem_reps _ _).mpr ((sortBy_perm stateLE l.length l).mem_iff.mpr hit)
  have hp : (ordered w).Perm w := sortBy_perm _ _ _
  have hf : (ordered w).toFinset = w.toFinset := by
    ext a
    simp only [List.mem_toFinset, hp.mem_iff]
  exact ⟨ordered w,hs,hp.nodup_iff.mpr hWN,(hf.trans hWE).symm ▸ tight⟩

theorem tight_complete {k m : ℕ} {states : List (List Sig)} {v : List Sig} (hv : v ∈ states)
    (hn : v.Nodup) (hl : TightRun (project crownPick) m v.toFinset) (hle : m ≤ k) :
    solveTight k states = true := by
  induction k generalizing m states v with
  | zero =>
    have eq : m = 0 := by omega
    subst m
    have he : v.toFinset = {target} := hl
    have hp : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hn (by simp) (by simp [he])
    simpa [solveTight, List.perm_singleton.mp hp] using hv
  | succ k ih =>
    cases m with
    | zero =>
      have he : v.toFinset = {target} := hl
      have hp : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hn (by simp) (by simp [he])
      have hs : [target] ∈ states := List.perm_singleton.mp hp ▸ hv
      simp [solveTight, hs]
    | succ m =>
      obtain ⟨w,hw,hN,hW⟩ := chooseTight (k := k) hv hn hl (by omega)
      have hit := ih hw hN hW (by omega)
      simp [solveTight,hit]

def TightNoLive (k : ℕ) (v : List Sig) : Prop :=
  ∀ n ≤ k, ¬ TightRun (project crownPick) n v.toFinset

theorem rejectTightLeaf {k : ℕ} {v : List Sig} (hn : v.Nodup) (h : solveTight k [v] = false) :
    TightNoLive k v := by
  intro n hn' hlive
  have hit := tight_complete (List.mem_singleton_self v) hn hlive hn'
  rw [h] at hit
  contradiction

theorem rejectTightBranches {k : ℕ} {v : List Sig} (hn : v.Nodup) (hnt : v ≠ [target])
    (h : ∀ w ∈ tightNext k [v], TightNoLive k w) : TightNoLive (k+1) v := by
  intro n hn' live
  cases n with
  | zero =>
    have he : v.toFinset = {target} := live
    have hp : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hn (by simp) (by simp [he])
    exact hnt (List.perm_singleton.mp hp)
  | succ m =>
    obtain ⟨w, hw, _, hlive⟩ := chooseTight (k := k) (List.mem_singleton_self v) hn live (by omega)
    exact h w hw m (by omega) hlive


def repLeft (m : ℕ × ℕ × Bool × Bool × Bool) : Sig := raw2.getD m.1 zero
def repRight (m : ℕ × ℕ × Bool × Bool × Bool) : Sig := raw2.getD m.2.1 zero
def repTail (m : ℕ × ℕ × Bool × Bool × Bool) : Finset Sig :=
  ((if m.2.2.2.1 then [repLeft m] else []) ++ (if m.2.2.2.2 then [repRight m] else []) ++
    dropped [repLeft m, repRight m] raw2).toFinset
def repSignal (m : ℕ × ℕ × Bool × Bool × Bool) : Sig := bin m.2.2.1 (repLeft m) (repRight m)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rep_spec : ∀ i : Fin 30,
    let m := repAt i.val
    raw2.toFinset = insert (repLeft m) (insert (repRight m) (repTail m)) ∧
      (replayRoot m).toFinset = insert (repSignal m) (repTail m) ∧
      repSignal m ∉ raw2.toFinset ∧ (replayRoot m).Nodup := by
  decide +kernel

theorem rejectRep (i : Fin 30)
    (checked : permitted raw2 (replayRoot (repAt i.val)) = true →
      TightNoLive 10 (replayRoot (repAt i.val))) :
    NoLive 10 (replayRoot (repAt i.val)) := by
  intro n hn hLive
  let m := repAt i.val
  let a := repLeft m
  let b := repRight m
  let U := repTail m
  let z := repSignal m
  let τ := project crownPick
  have sp := rep_spec i
  change raw2.toFinset = insert a (insert b U) ∧
    (replayRoot m).toFinset = insert z U ∧ z ∉ raw2.toFinset ∧ (replayRoot m).Nodup at sp
  obtain ⟨he,hv,hf,hnd⟩ := sp
  have hu : U ⊆ raw2.toFinset := by
    rw [he]
    exact fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have fresh : z ∉ U := fun hz => hf (hu hz)
  have hRank := count_saved τ (project_bin _) m.2.2.1 a b U fresh
  change zeros τ (insert a (insert b U)) ≤ zeros τ (insert z U) +
    saved τ (insert a (insert b U)) z at hRank
  rw [← he] at hRank
  have allowed : permitted raw2 (replayRoot m) = true ↔
      zeros τ (insert z U) + saved τ raw2.toFinset z ≤ zeros τ raw2.toFinset := by
    rw [permitted, decide_eq_true_eq, zeros_match (by decide +kernel : raw2.Nodup),
      zeros_match hnd, saves_match hv hf hu, hv]
  have noShort (l : ℕ) (T : Finset Sig) (hL : Live l 0 T)
      (hS : T ⊆ (insert z U).image τ)
      (hBudget : l + zeros τ raw2.toFinset + 1 ≤ n + saved τ raw2.toFinset z) : False := by
    obtain ⟨q,V,hcost,hQ,hSub⟩ := lift_projected_step τ (project_bin _) m.2.2.1 a b U hL hS
    change q + saved τ (insert a (insert b U)) z ≤ l+1 at hcost
    rw [← he] at hcost hSub
    have hMin := crown_min hQ hSub
    have hZero := crown_zeros
    change 4 ≤ zeros τ raw2.toFinset at hZero
    omega
  by_cases hp : permitted raw2 (replayRoot m) = true
  · rcases tight_or_short τ (project_target _) (project_bin _) hLive with good | ⟨l,T,hL,hP,hS⟩
    · exact checked hp n hn good
    · rw [hv] at hL hS
      exact noShort l T hP hS (by omega)
  · have hbad : zeros τ raw2.toFinset <
        zeros τ (insert z U) + saved τ raw2.toFinset z := by
      exact Nat.lt_of_not_ge (fun hh => hp (allowed.mpr hh))
    obtain ⟨l,T,hL,hP,hS⟩ := project_live τ (project_target _) (project_bin _) hLive
    rw [hv] at hL hS
    exact noShort l T hP hS (by omega)


def decodeSig (z : ℕ × ℕ) : Sig :=
  let p := (List.range 9).foldl
    (fun p i => if z.1.testBit i then p ||| (65535 <<< (16*i)) else p) 0
  let n2 := z.2 ||| (z.2 <<< 16)
  let n4 := n2 ||| (n2 <<< 32)
  let n8 := n4 ||| (n4 <<< 64)
  let n16 := n8 ||| (n8 <<< 128)
  (BitVec.ofNat 320 (p ||| (p <<< 144) ||| (p <<< 288)),
    BitVec.ofNat 320 (n16 ||| (n4 <<< 256)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed0 : permitted raw2 (replayRoot (repAt 0)) = false := by decide +kernel

def v0 : List Sig := replayRoot (repAt 1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check0 : solveTight 10 [v0] = false := by decide +kernel
theorem cert0 : TightNoLive 10 v0 := rejectTightLeaf (by decide +kernel) check0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed2 : permitted raw2 (replayRoot (repAt 2)) = false := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed3 : permitted raw2 (replayRoot (repAt 3)) = false := by decide +kernel

def v1 : List Sig := replayRoot (repAt 4)

def v2 : List Sig := [(0x0, 0x4), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check2 : solveTight 9 [v2] = false := by decide +kernel
theorem cert2 : TightNoLive 9 v2 := rejectTightLeaf (by decide +kernel) check2

def v3 : List Sig := [(0x0, 0x100), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check3 : solveTight 9 [v3] = false := by decide +kernel
theorem cert3 : TightNoLive 9 v3 := rejectTightLeaf (by decide +kernel) check3

def v4 : List Sig := [(0x0, 0x800), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check4 : solveTight 9 [v4] = false := by decide +kernel
theorem cert4 : TightNoLive 9 v4 := rejectTightLeaf (by decide +kernel) check4

def v5 : List Sig := [(0x4, 0x0), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check5 : solveTight 9 [v5] = false := by decide +kernel
theorem cert5 : TightNoLive 9 v5 := rejectTightLeaf (by decide +kernel) check5

def v6 : List Sig := [(0x8, 0x0), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check6 : solveTight 9 [v6] = false := by decide +kernel
theorem cert6 : TightNoLive 9 v6 := rejectTightLeaf (by decide +kernel) check6

def v7 : List Sig := [(0x20, 0x0), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check7 : solveTight 9 [v7] = false := by decide +kernel
theorem cert7 : TightNoLive 9 v7 := rejectTightLeaf (by decide +kernel) check7

def v8 : List Sig := [(0x24, 0x2808), (0x40, 0x0), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check8 : solveTight 9 [v8] = false := by decide +kernel
theorem cert8 : TightNoLive 9 v8 := rejectTightLeaf (by decide +kernel) check8

def v9 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x64, 0x29c8), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check9 : solveTight 9 [v9] = false := by decide +kernel
theorem cert9 : TightNoLive 9 v9 := rejectTightLeaf (by decide +kernel) check9

def v10 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x80, 0x0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check10 : solveTight 9 [v10] = false := by decide +kernel
theorem cert10 : TightNoLive 9 v10 := rejectTightLeaf (by decide +kernel) check10

def v11 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0xac, 0x6918), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check11 : solveTight 9 [v11] = false := by decide +kernel
theorem cert11 : TightNoLive 9 v11 := rejectTightLeaf (by decide +kernel) check11

def v12 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0xe8, 0x41d0), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check12 : solveTight 9 [v12] = false := by decide +kernel
theorem cert12 : TightNoLive 9 v12 := rejectTightLeaf (by decide +kernel) check12

def v13 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x100, 0x0), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check13 : solveTight 9 [v13] = false := by decide +kernel
theorem cert13 : TightNoLive 9 v13 := rejectTightLeaf (by decide +kernel) check13

def v14 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x160, 0x81e4), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check14 : solveTight 9 [v14] = false := by decide +kernel
theorem cert14 : TightNoLive 9 v14 := rejectTightLeaf (by decide +kernel) check14

def v15 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x164, 0xa82c), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check15 : solveTight 9 [v15] = false := by decide +kernel
theorem cert15 : TightNoLive 9 v15 := rejectTightLeaf (by decide +kernel) check15

def v16 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x188, 0x4f10), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check16 : solveTight 9 [v16] = false := by decide +kernel
theorem cert16 : TightNoLive 9 v16 := rejectTightLeaf (by decide +kernel) check16

def v17 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1a4, 0x2e08), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check17 : solveTight 9 [v17] = false := by decide +kernel
theorem cert17 : TightNoLive 9 v17 := rejectTightLeaf (by decide +kernel) check17

def v18 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1c0, 0x8e24), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check18 : solveTight 9 [v18] = false := by decide +kernel
theorem cert18 : TightNoLive 9 v18 := rejectTightLeaf (by decide +kernel) check18

def v19 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1c8, 0xc134), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check19 : solveTight 9 [v19] = false := by decide +kernel
theorem cert19 : TightNoLive 9 v19 := rejectTightLeaf (by decide +kernel) check19

def v20 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1e0, 0xfc0), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check20 : solveTight 9 [v20] = false := by decide +kernel
theorem cert20 : TightNoLive 9 v20 := rejectTightLeaf (by decide +kernel) check20

def v21 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247), (0x3e, 0x2a4f)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check21 : solveTight 9 [v21] = false := by decide +kernel
theorem cert21 : TightNoLive 9 v21 := rejectTightLeaf (by decide +kernel) check21

def v22 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247), (0x7e, 0x3c7)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check22 : solveTight 9 [v22] = false := by decide +kernel
theorem cert22 : TightNoLive 9 v22 := rejectTightLeaf (by decide +kernel) check22

def v23 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247), (0x9e, 0x4357)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check23 : solveTight 9 [v23] = false := by decide +kernel
theorem cert23 : TightNoLive 9 v23 := rejectTightLeaf (by decide +kernel) check23

def v24 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247), (0x15e, 0x8267)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check24 : solveTight 9 [v24] = false := by decide +kernel
theorem cert24 : TightNoLive 9 v24 := rejectTightLeaf (by decide +kernel) check24

def v25 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247), (0x19e, 0xe47)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check25 : solveTight 9 [v25] = false := by decide +kernel
theorem cert25 : TightNoLive 9 v25 := rejectTightLeaf (by decide +kernel) check25

def v26 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x1e, 0x247), (0x26, 0xf808)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check26 : solveTight 9 [v26] = false := by decide +kernel
theorem cert26 : TightNoLive 9 v26 := rejectTightLeaf (by decide +kernel) check26

def v27 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x1e, 0x247), (0x8a, 0xf110)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check27 : solveTight 9 [v27] = false := by decide +kernel
theorem cert27 : TightNoLive 9 v27 := rejectTightLeaf (by decide +kernel) check27

def v28 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x35, 0x2838), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check28 : solveTight 9 [v28] = false := by decide +kernel
theorem cert28 : TightNoLive 9 v28 := rejectTightLeaf (by decide +kernel) check28

def v29 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x99, 0x4138), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check29 : solveTight 9 [v29] = false := by decide +kernel
theorem cert29 : TightNoLive 9 v29 := rejectTightLeaf (by decide +kernel) check29

def v30 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x11, 0x38), (0x61, 0x15c2), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check30 : solveTight 9 [v30] = false := by decide +kernel
theorem cert30 : TightNoLive 9 v30 := rejectTightLeaf (by decide +kernel) check30

def v31 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x11, 0x38), (0x181, 0x1e82), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check31 : solveTight 9 [v31] = false := by decide +kernel
theorem cert31 : TightNoLive 9 v31 := rejectTightLeaf (by decide +kernel) check31

def v32 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247), (0x1f, 0x16c7)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check32 : solveTight 9 [v32] = false := by decide +kernel
theorem cert32 : TightNoLive 9 v32 := rejectTightLeaf (by decide +kernel) check32

def v33 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x1a4, 0x2e08), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check33 : solveTight 9 [v33] = false := by decide +kernel
theorem cert33 : TightNoLive 9 v33 := rejectTightLeaf (by decide +kernel) check33

def v34 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x11, 0x38), (0x181, 0x1e82), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check34 : solveTight 9 [v34] = false := by decide +kernel
theorem cert34 : TightNoLive 9 v34 := rejectTightLeaf (by decide +kernel) check34

def v35 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x1e, 0x247), (0x8a, 0xf110)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check35 : solveTight 9 [v35] = false := by decide +kernel
theorem cert35 : TightNoLive 9 v35 := rejectTightLeaf (by decide +kernel) check35

def v36 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x99, 0x4138), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check36 : solveTight 9 [v36] = false := by decide +kernel
theorem cert36 : TightNoLive 9 v36 := rejectTightLeaf (by decide +kernel) check36

def v37 : List Sig := [(0x24, 0x2808), (0x88, 0x4110), (0xe8, 0x41d0), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check37 : solveTight 9 [v37] = false := by decide +kernel
theorem cert37 : TightNoLive 9 v37 := rejectTightLeaf (by decide +kernel) check37

def v38 : List Sig := [(0x24, 0x2808), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x11, 0x38), (0x61, 0x15c2), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check38 : solveTight 9 [v38] = false := by decide +kernel
theorem cert38 : TightNoLive 9 v38 := rejectTightLeaf (by decide +kernel) check38

def v39 : List Sig := [(0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x1e, 0x247), (0x26, 0xf808)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check39 : solveTight 9 [v39] = false := by decide +kernel
theorem cert39 : TightNoLive 9 v39 := rejectTightLeaf (by decide +kernel) check39

def v40 : List Sig := [(0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1, 0x1482), (0x35, 0x2838), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check40 : solveTight 9 [v40] = false := by decide +kernel
theorem cert40 : TightNoLive 9 v40 := rejectTightLeaf (by decide +kernel) check40
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem split1 : tightNext 9 [v1] = [v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40] := by decide +kernel
theorem cert1 : TightNoLive 10 v1 := by
  apply rejectTightBranches (by decide +kernel) (by decide +kernel)
  intro w hw
  rw [split1] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10
  · exact cert11
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert15
  · exact cert16
  · exact cert17
  · exact cert18
  · exact cert19
  · exact cert20
  · exact cert21
  · exact cert22
  · exact cert23
  · exact cert24
  · exact cert25
  · exact cert26
  · exact cert27
  · exact cert28
  · exact cert29
  · exact cert30
  · exact cert31
  · exact cert32
  · exact cert33
  · exact cert34
  · exact cert35
  · exact cert36
  · exact cert37
  · exact cert38
  · exact cert39
  · exact cert40
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed5 : permitted raw2 (replayRoot (repAt 5)) = false := by decide +kernel

def v41 : List Sig := replayRoot (repAt 6)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check41 : solveTight 10 [v41] = false := by decide +kernel
theorem cert41 : TightNoLive 10 v41 := rejectTightLeaf (by decide +kernel) check41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed7 : permitted raw2 (replayRoot (repAt 7)) = false := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed8 : permitted raw2 (replayRoot (repAt 8)) = false := by decide +kernel

def v42 : List Sig := replayRoot (repAt 9)

def v43 : List Sig := [(0x0, 0x4), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check43 : solveTight 9 [v43] = false := by decide +kernel
theorem cert43 : TightNoLive 9 v43 := rejectTightLeaf (by decide +kernel) check43

def v44 : List Sig := [(0x0, 0x100), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check44 : solveTight 9 [v44] = false := by decide +kernel
theorem cert44 : TightNoLive 9 v44 := rejectTightLeaf (by decide +kernel) check44

def v45 : List Sig := [(0x0, 0x800), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check45 : solveTight 9 [v45] = false := by decide +kernel
theorem cert45 : TightNoLive 9 v45 := rejectTightLeaf (by decide +kernel) check45

def v46 : List Sig := [(0x4, 0x0), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check46 : solveTight 9 [v46] = false := by decide +kernel
theorem cert46 : TightNoLive 9 v46 := rejectTightLeaf (by decide +kernel) check46

def v47 : List Sig := [(0x8, 0x0), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check47 : solveTight 9 [v47] = false := by decide +kernel
theorem cert47 : TightNoLive 9 v47 := rejectTightLeaf (by decide +kernel) check47

def v48 : List Sig := [(0x20, 0x0), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check48 : solveTight 9 [v48] = false := by decide +kernel
theorem cert48 : TightNoLive 9 v48 := rejectTightLeaf (by decide +kernel) check48

def v49 : List Sig := [(0x24, 0x2808), (0x40, 0x0), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check49 : solveTight 9 [v49] = false := by decide +kernel
theorem cert49 : TightNoLive 9 v49 := rejectTightLeaf (by decide +kernel) check49

def v50 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x64, 0x29c8), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check50 : solveTight 9 [v50] = false := by decide +kernel
theorem cert50 : TightNoLive 9 v50 := rejectTightLeaf (by decide +kernel) check50

def v51 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x80, 0x0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check51 : solveTight 9 [v51] = false := by decide +kernel
theorem cert51 : TightNoLive 9 v51 := rejectTightLeaf (by decide +kernel) check51

def v52 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0xac, 0x6918), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check52 : solveTight 9 [v52] = false := by decide +kernel
theorem cert52 : TightNoLive 9 v52 := rejectTightLeaf (by decide +kernel) check52

def v53 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0xe8, 0x41d0), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check53 : solveTight 9 [v53] = false := by decide +kernel
theorem cert53 : TightNoLive 9 v53 := rejectTightLeaf (by decide +kernel) check53

def v54 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x100, 0x0), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check54 : solveTight 9 [v54] = false := by decide +kernel
theorem cert54 : TightNoLive 9 v54 := rejectTightLeaf (by decide +kernel) check54

def v55 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x160, 0x81e4), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check55 : solveTight 9 [v55] = false := by decide +kernel
theorem cert55 : TightNoLive 9 v55 := rejectTightLeaf (by decide +kernel) check55

def v56 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x164, 0xa82c), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check56 : solveTight 9 [v56] = false := by decide +kernel
theorem cert56 : TightNoLive 9 v56 := rejectTightLeaf (by decide +kernel) check56

def v57 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x188, 0x4f10), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check57 : solveTight 9 [v57] = false := by decide +kernel
theorem cert57 : TightNoLive 9 v57 := rejectTightLeaf (by decide +kernel) check57

def v58 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1a4, 0x2e08), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check58 : solveTight 9 [v58] = false := by decide +kernel
theorem cert58 : TightNoLive 9 v58 := rejectTightLeaf (by decide +kernel) check58

def v59 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1c0, 0x8e24), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check59 : solveTight 9 [v59] = false := by decide +kernel
theorem cert59 : TightNoLive 9 v59 := rejectTightLeaf (by decide +kernel) check59

def v60 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1c8, 0xc134), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check60 : solveTight 9 [v60] = false := by decide +kernel
theorem cert60 : TightNoLive 9 v60 := rejectTightLeaf (by decide +kernel) check60

def v61 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1e0, 0xfc0), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check61 : solveTight 9 [v61] = false := by decide +kernel
theorem cert61 : TightNoLive 9 v61 := rejectTightLeaf (by decide +kernel) check61

def v62 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2d, 0x3c8f), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check62 : solveTight 9 [v62] = false := by decide +kernel
theorem cert62 : TightNoLive 9 v62 := rejectTightLeaf (by decide +kernel) check62

def v63 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x6d, 0x15c7), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check63 : solveTight 9 [v63] = false := by decide +kernel
theorem cert63 : TightNoLive 9 v63 := rejectTightLeaf (by decide +kernel) check63

def v64 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x8d, 0x5597), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check64 : solveTight 9 [v64] = false := by decide +kernel
theorem cert64 : TightNoLive 9 v64 := rejectTightLeaf (by decide +kernel) check64

def v65 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x14d, 0x94a7), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check65 : solveTight 9 [v65] = false := by decide +kernel
theorem cert65 : TightNoLive 9 v65 := rejectTightLeaf (by decide +kernel) check65

def v66 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x18d, 0x1e87), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check66 : solveTight 9 [v66] = false := by decide +kernel
theorem cert66 : TightNoLive 9 v66 := rejectTightLeaf (by decide +kernel) check66

def v67 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x72, 0x3c1)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check67 : solveTight 9 [v67] = false := by decide +kernel
theorem cert67 : TightNoLive 9 v67 := rejectTightLeaf (by decide +kernel) check67

def v68 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x192, 0xe41)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check68 : solveTight 9 [v68] = false := by decide +kernel
theorem cert68 : TightNoLive 9 v68 := rejectTightLeaf (by decide +kernel) check68

def v69 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x12, 0x241), (0x26, 0xf808)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check69 : solveTight 9 [v69] = false := by decide +kernel
theorem cert69 : TightNoLive 9 v69 := rejectTightLeaf (by decide +kernel) check69

def v70 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x12, 0x241), (0x8a, 0xf110)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check70 : solveTight 9 [v70] = false := by decide +kernel
theorem cert70 : TightNoLive 9 v70 := rejectTightLeaf (by decide +kernel) check70

def v71 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x12, 0x241), (0x142, 0xf024)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check71 : solveTight 9 [v71] = false := by decide +kernel
theorem cert71 : TightNoLive 9 v71 := rejectTightLeaf (by decide +kernel) check71

def v72 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x35, 0x2838), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check72 : solveTight 9 [v72] = false := by decide +kernel
theorem cert72 : TightNoLive 9 v72 := rejectTightLeaf (by decide +kernel) check72

def v73 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x99, 0x4138), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check73 : solveTight 9 [v73] = false := by decide +kernel
theorem cert73 : TightNoLive 9 v73 := rejectTightLeaf (by decide +kernel) check73

def v74 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x1a4, 0x2e08), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check74 : solveTight 9 [v74] = false := by decide +kernel
theorem cert74 : TightNoLive 9 v74 := rejectTightLeaf (by decide +kernel) check74

def v75 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x192, 0xe41)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check75 : solveTight 9 [v75] = false := by decide +kernel
theorem cert75 : TightNoLive 9 v75 := rejectTightLeaf (by decide +kernel) check75

def v76 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x12, 0x241), (0x142, 0xf024)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check76 : solveTight 9 [v76] = false := by decide +kernel
theorem cert76 : TightNoLive 9 v76 := rejectTightLeaf (by decide +kernel) check76

def v77 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x99, 0x4138), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check77 : solveTight 9 [v77] = false := by decide +kernel
theorem cert77 : TightNoLive 9 v77 := rejectTightLeaf (by decide +kernel) check77

def v78 : List Sig := [(0x24, 0x2808), (0x88, 0x4110), (0xe8, 0x41d0), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check78 : solveTight 9 [v78] = false := by decide +kernel
theorem cert78 : TightNoLive 9 v78 := rejectTightLeaf (by decide +kernel) check78

def v79 : List Sig := [(0x24, 0x2808), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x72, 0x3c1)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check79 : solveTight 9 [v79] = false := by decide +kernel
theorem cert79 : TightNoLive 9 v79 := rejectTightLeaf (by decide +kernel) check79

def v80 : List Sig := [(0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x35, 0x2838), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check80 : solveTight 9 [v80] = false := by decide +kernel
theorem cert80 : TightNoLive 9 v80 := rejectTightLeaf (by decide +kernel) check80
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem split42 : tightNext 9 [v42] = [v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64, v65, v66, v67, v68, v69, v70, v71, v72, v73, v74, v75, v76, v77, v78, v79, v80] := by decide +kernel
theorem cert42 : TightNoLive 10 v42 := by
  apply rejectTightBranches (by decide +kernel) (by decide +kernel)
  intro w hw
  rw [split42] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert43
  · exact cert44
  · exact cert45
  · exact cert46
  · exact cert47
  · exact cert48
  · exact cert49
  · exact cert50
  · exact cert51
  · exact cert52
  · exact cert53
  · exact cert54
  · exact cert55
  · exact cert56
  · exact cert57
  · exact cert58
  · exact cert59
  · exact cert60
  · exact cert61
  · exact cert62
  · exact cert63
  · exact cert64
  · exact cert65
  · exact cert66
  · exact cert67
  · exact cert68
  · exact cert69
  · exact cert70
  · exact cert71
  · exact cert72
  · exact cert73
  · exact cert74
  · exact cert75
  · exact cert76
  · exact cert77
  · exact cert78
  · exact cert79
  · exact cert80
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed10 : permitted raw2 (replayRoot (repAt 10)) = false := by decide +kernel

def v81 : List Sig := replayRoot (repAt 11)

def v82 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check82 : solveTight 9 [v82] = false := by decide +kernel
theorem cert82 : TightNoLive 9 v82 := rejectTightLeaf (by decide +kernel) check82

def v83 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x72, 0x3c1)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check83 : solveTight 9 [v83] = false := by decide +kernel
theorem cert83 : TightNoLive 9 v83 := rejectTightLeaf (by decide +kernel) check83

def v84 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x192, 0xe41)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check84 : solveTight 9 [v84] = false := by decide +kernel
theorem cert84 : TightNoLive 9 v84 := rejectTightLeaf (by decide +kernel) check84

def v85 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x12, 0x241), (0x26, 0xf808)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check85 : solveTight 9 [v85] = false := by decide +kernel
theorem cert85 : TightNoLive 9 v85 := rejectTightLeaf (by decide +kernel) check85

def v86 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x12, 0x241), (0x8a, 0xf110)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check86 : solveTight 9 [v86] = false := by decide +kernel
theorem cert86 : TightNoLive 9 v86 := rejectTightLeaf (by decide +kernel) check86

def v87 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x12, 0x241), (0x142, 0xf024)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check87 : solveTight 9 [v87] = false := by decide +kernel
theorem cert87 : TightNoLive 9 v87 := rejectTightLeaf (by decide +kernel) check87

def v88 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x35, 0x2838), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check88 : solveTight 9 [v88] = false := by decide +kernel
theorem cert88 : TightNoLive 9 v88 := rejectTightLeaf (by decide +kernel) check88

def v89 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x99, 0x4138), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check89 : solveTight 9 [v89] = false := by decide +kernel
theorem cert89 : TightNoLive 9 v89 := rejectTightLeaf (by decide +kernel) check89

def v90 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x11, 0x38), (0x6d, 0x15c7), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check90 : solveTight 9 [v90] = false := by decide +kernel
theorem cert90 : TightNoLive 9 v90 := rejectTightLeaf (by decide +kernel) check90

def v91 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x11, 0x38), (0x18d, 0x1e87), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check91 : solveTight 9 [v91] = false := by decide +kernel
theorem cert91 : TightNoLive 9 v91 := rejectTightLeaf (by decide +kernel) check91

def v92 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x1a4, 0x2e08), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check92 : solveTight 9 [v92] = false := by decide +kernel
theorem cert92 : TightNoLive 9 v92 := rejectTightLeaf (by decide +kernel) check92

def v93 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x192, 0xe41)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check93 : solveTight 9 [v93] = false := by decide +kernel
theorem cert93 : TightNoLive 9 v93 := rejectTightLeaf (by decide +kernel) check93

def v94 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check94 : solveTight 9 [v94] = false := by decide +kernel
theorem cert94 : TightNoLive 9 v94 := rejectTightLeaf (by decide +kernel) check94

def v95 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x12, 0x241), (0x142, 0xf024)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check95 : solveTight 9 [v95] = false := by decide +kernel
theorem cert95 : TightNoLive 9 v95 := rejectTightLeaf (by decide +kernel) check95

def v96 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x60, 0x1c0), (0xe8, 0x41d0), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check96 : solveTight 9 [v96] = false := by decide +kernel
theorem cert96 : TightNoLive 9 v96 := rejectTightLeaf (by decide +kernel) check96

def v97 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x60, 0x1c0), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x12, 0x241), (0x8a, 0xf110)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check97 : solveTight 9 [v97] = false := by decide +kernel
theorem cert97 : TightNoLive 9 v97 := rejectTightLeaf (by decide +kernel) check97

def v98 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x60, 0x1c0), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x99, 0x4138), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check98 : solveTight 9 [v98] = false := by decide +kernel
theorem cert98 : TightNoLive 9 v98 := rejectTightLeaf (by decide +kernel) check98

def v99 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x88, 0x4110), (0xe8, 0x41d0), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check99 : solveTight 9 [v99] = false := by decide +kernel
theorem cert99 : TightNoLive 9 v99 := rejectTightLeaf (by decide +kernel) check99

def v100 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x72, 0x3c1)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check100 : solveTight 9 [v100] = false := by decide +kernel
theorem cert100 : TightNoLive 9 v100 := rejectTightLeaf (by decide +kernel) check100

def v101 : List Sig := [(0xc, 0x7), (0x24, 0x2808), (0xe8, 0x41d0), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check101 : solveTight 9 [v101] = false := by decide +kernel
theorem cert101 : TightNoLive 9 v101 := rejectTightLeaf (by decide +kernel) check101

def v102 : List Sig := [(0xc, 0x7), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x1a4, 0x2e08), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check102 : solveTight 9 [v102] = false := by decide +kernel
theorem cert102 : TightNoLive 9 v102 := rejectTightLeaf (by decide +kernel) check102

def v103 : List Sig := [(0xc, 0x7), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x12, 0x241), (0x26, 0xf808)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check103 : solveTight 9 [v103] = false := by decide +kernel
theorem cert103 : TightNoLive 9 v103 := rejectTightLeaf (by decide +kernel) check103

def v104 : List Sig := [(0xc, 0x7), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x35, 0x2838), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check104 : solveTight 9 [v104] = false := by decide +kernel
theorem cert104 : TightNoLive 9 v104 := rejectTightLeaf (by decide +kernel) check104

def v105 : List Sig := [(0xc, 0x7), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x1a4, 0x2e08), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check105 : solveTight 9 [v105] = false := by decide +kernel
theorem cert105 : TightNoLive 9 v105 := rejectTightLeaf (by decide +kernel) check105

def v106 : List Sig := [(0x24, 0x2808), (0x2c, 0x280f), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check106 : solveTight 9 [v106] = false := by decide +kernel
theorem cert106 : TightNoLive 9 v106 := rejectTightLeaf (by decide +kernel) check106

def v107 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x6c, 0x1c7), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check107 : solveTight 9 [v107] = false := by decide +kernel
theorem cert107 : TightNoLive 9 v107 := rejectTightLeaf (by decide +kernel) check107

def v108 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x8c, 0x4117), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check108 : solveTight 9 [v108] = false := by decide +kernel
theorem cert108 : TightNoLive 9 v108 := rejectTightLeaf (by decide +kernel) check108

def v109 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x14c, 0x8027), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check109 : solveTight 9 [v109] = false := by decide +kernel
theorem cert109 : TightNoLive 9 v109 := rejectTightLeaf (by decide +kernel) check109

def v110 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0x18c, 0xe07), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check110 : solveTight 9 [v110] = false := by decide +kernel
theorem cert110 : TightNoLive 9 v110 := rejectTightLeaf (by decide +kernel) check110

def v111 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x140, 0x8024), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x1e, 0x247)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check111 : solveTight 9 [v111] = false := by decide +kernel
theorem cert111 : TightNoLive 9 v111 := rejectTightLeaf (by decide +kernel) check111

def v112 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0xd, 0x1487), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check112 : solveTight 9 [v112] = false := by decide +kernel
theorem cert112 : TightNoLive 9 v112 := rejectTightLeaf (by decide +kernel) check112
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem split81 : tightNext 9 [v81] = [v43, v46, v47, v82, v83, v84, v85, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112] := by decide +kernel
theorem cert81 : TightNoLive 10 v81 := by
  apply rejectTightBranches (by decide +kernel) (by decide +kernel)
  intro w hw
  rw [split81] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert43
  · exact cert46
  · exact cert47
  · exact cert82
  · exact cert83
  · exact cert84
  · exact cert85
  · exact cert86
  · exact cert87
  · exact cert88
  · exact cert89
  · exact cert90
  · exact cert91
  · exact cert92
  · exact cert93
  · exact cert94
  · exact cert95
  · exact cert96
  · exact cert97
  · exact cert98
  · exact cert99
  · exact cert100
  · exact cert101
  · exact cert102
  · exact cert103
  · exact cert104
  · exact cert105
  · exact cert106
  · exact cert107
  · exact cert108
  · exact cert109
  · exact cert110
  · exact cert111
  · exact cert112
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed12 : permitted raw2 (replayRoot (repAt 12)) = false := by decide +kernel

def v113 : List Sig := replayRoot (repAt 13)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check113 : solveTight 10 [v113] = false := by decide +kernel
theorem cert113 : TightNoLive 10 v113 := rejectTightLeaf (by decide +kernel) check113

def v114 : List Sig := replayRoot (repAt 14)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check114 : solveTight 10 [v114] = false := by decide +kernel
theorem cert114 : TightNoLive 10 v114 := rejectTightLeaf (by decide +kernel) check114

def v115 : List Sig := replayRoot (repAt 15)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check115 : solveTight 10 [v115] = false := by decide +kernel
theorem cert115 : TightNoLive 10 v115 := rejectTightLeaf (by decide +kernel) check115

def v116 : List Sig := replayRoot (repAt 16)

def v117 : List Sig := [(0x0, 0x100), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check117 : solveTight 9 [v117] = false := by decide +kernel
theorem cert117 : TightNoLive 9 v117 := rejectTightLeaf (by decide +kernel) check117

def v118 : List Sig := [(0x0, 0x800), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check118 : solveTight 9 [v118] = false := by decide +kernel
theorem cert118 : TightNoLive 9 v118 := rejectTightLeaf (by decide +kernel) check118

def v119 : List Sig := [(0x4, 0x0), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check119 : solveTight 9 [v119] = false := by decide +kernel
theorem cert119 : TightNoLive 9 v119 := rejectTightLeaf (by decide +kernel) check119

def v120 : List Sig := [(0x8, 0x0), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check120 : solveTight 9 [v120] = false := by decide +kernel
theorem cert120 : TightNoLive 9 v120 := rejectTightLeaf (by decide +kernel) check120

def v121 : List Sig := [(0x20, 0x0), (0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check121 : solveTight 9 [v121] = false := by decide +kernel
theorem cert121 : TightNoLive 9 v121 := rejectTightLeaf (by decide +kernel) check121

def v122 : List Sig := [(0x24, 0x2808), (0x40, 0x0), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check122 : solveTight 9 [v122] = false := by decide +kernel
theorem cert122 : TightNoLive 9 v122 := rejectTightLeaf (by decide +kernel) check122

def v123 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x64, 0x29c8), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check123 : solveTight 9 [v123] = false := by decide +kernel
theorem cert123 : TightNoLive 9 v123 := rejectTightLeaf (by decide +kernel) check123

def v124 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x80, 0x0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check124 : solveTight 9 [v124] = false := by decide +kernel
theorem cert124 : TightNoLive 9 v124 := rejectTightLeaf (by decide +kernel) check124

def v125 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0xac, 0x6918), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check125 : solveTight 9 [v125] = false := by decide +kernel
theorem cert125 : TightNoLive 9 v125 := rejectTightLeaf (by decide +kernel) check125

def v126 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0xe8, 0x41d0), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check126 : solveTight 9 [v126] = false := by decide +kernel
theorem cert126 : TightNoLive 9 v126 := rejectTightLeaf (by decide +kernel) check126

def v127 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x100, 0x0), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check127 : solveTight 9 [v127] = false := by decide +kernel
theorem cert127 : TightNoLive 9 v127 := rejectTightLeaf (by decide +kernel) check127

def v128 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x16c, 0x81e7), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check128 : solveTight 9 [v128] = false := by decide +kernel
theorem cert128 : TightNoLive 9 v128 := rejectTightLeaf (by decide +kernel) check128

def v129 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x16c, 0xa82f), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check129 : solveTight 9 [v129] = false := by decide +kernel
theorem cert129 : TightNoLive 9 v129 := rejectTightLeaf (by decide +kernel) check129

def v130 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x188, 0x4f10), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check130 : solveTight 9 [v130] = false := by decide +kernel
theorem cert130 : TightNoLive 9 v130 := rejectTightLeaf (by decide +kernel) check130

def v131 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1a4, 0x2e08), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check131 : solveTight 9 [v131] = false := by decide +kernel
theorem cert131 : TightNoLive 9 v131 := rejectTightLeaf (by decide +kernel) check131

def v132 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1cc, 0x8e27), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check132 : solveTight 9 [v132] = false := by decide +kernel
theorem cert132 : TightNoLive 9 v132 := rejectTightLeaf (by decide +kernel) check132

def v133 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1cc, 0xc137), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check133 : solveTight 9 [v133] = false := by decide +kernel
theorem cert133 : TightNoLive 9 v133 := rejectTightLeaf (by decide +kernel) check133

def v134 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1e0, 0xfc0), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check134 : solveTight 9 [v134] = false := by decide +kernel
theorem cert134 : TightNoLive 9 v134 := rejectTightLeaf (by decide +kernel) check134

def v135 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x72, 0x3c1)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check135 : solveTight 9 [v135] = false := by decide +kernel
theorem cert135 : TightNoLive 9 v135 := rejectTightLeaf (by decide +kernel) check135

def v136 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x192, 0xe41)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check136 : solveTight 9 [v136] = false := by decide +kernel
theorem cert136 : TightNoLive 9 v136 := rejectTightLeaf (by decide +kernel) check136

def v137 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x12, 0x241), (0x26, 0xf808)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check137 : solveTight 9 [v137] = false := by decide +kernel
theorem cert137 : TightNoLive 9 v137 := rejectTightLeaf (by decide +kernel) check137

def v138 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x12, 0x241), (0x8a, 0xf110)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check138 : solveTight 9 [v138] = false := by decide +kernel
theorem cert138 : TightNoLive 9 v138 := rejectTightLeaf (by decide +kernel) check138

def v139 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x35, 0x2838), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check139 : solveTight 9 [v139] = false := by decide +kernel
theorem cert139 : TightNoLive 9 v139 := rejectTightLeaf (by decide +kernel) check139

def v140 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x99, 0x4138), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check140 : solveTight 9 [v140] = false := by decide +kernel
theorem cert140 : TightNoLive 9 v140 := rejectTightLeaf (by decide +kernel) check140

def v141 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x11, 0x38), (0x61, 0x15c2), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check141 : solveTight 9 [v141] = false := by decide +kernel
theorem cert141 : TightNoLive 9 v141 := rejectTightLeaf (by decide +kernel) check141

def v142 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x11, 0x38), (0x181, 0x1e82), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check142 : solveTight 9 [v142] = false := by decide +kernel
theorem cert142 : TightNoLive 9 v142 := rejectTightLeaf (by decide +kernel) check142

def v143 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x11, 0x38), (0x12, 0x241), (0x3, 0xf482)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check143 : solveTight 9 [v143] = false := by decide +kernel
theorem cert143 : TightNoLive 9 v143 := rejectTightLeaf (by decide +kernel) check143

def v144 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x1a4, 0x2e08), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check144 : solveTight 9 [v144] = false := by decide +kernel
theorem cert144 : TightNoLive 9 v144 := rejectTightLeaf (by decide +kernel) check144

def v145 : List Sig := [(0x24, 0x2808), (0x60, 0x1c0), (0xe8, 0x41d0), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check145 : solveTight 9 [v145] = false := by decide +kernel
theorem cert145 : TightNoLive 9 v145 := rejectTightLeaf (by decide +kernel) check145

def v146 : List Sig := [(0x24, 0x2808), (0x88, 0x4110), (0xe8, 0x41d0), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check146 : solveTight 9 [v146] = false := by decide +kernel
theorem cert146 : TightNoLive 9 v146 := rejectTightLeaf (by decide +kernel) check146

def v147 : List Sig := [(0x24, 0x2808), (0xe8, 0x41d0), (0x14c, 0x8027), (0x180, 0xe00), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check147 : solveTight 9 [v147] = false := by decide +kernel
theorem cert147 : TightNoLive 9 v147 := rejectTightLeaf (by decide +kernel) check147

def v148 : List Sig := [(0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x180, 0xe00), (0x1a4, 0x2e08), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check148 : solveTight 9 [v148] = false := by decide +kernel
theorem cert148 : TightNoLive 9 v148 := rejectTightLeaf (by decide +kernel) check148

def v149 : List Sig := [(0x60, 0x1c0), (0x88, 0x4110), (0x14c, 0x8027), (0x1a4, 0x2e08), (0x1, 0x1482), (0x11, 0x38), (0x2, 0xf000), (0x12, 0x241)].map decodeSig
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check149 : solveTight 9 [v149] = false := by decide +kernel
theorem cert149 : TightNoLive 9 v149 := rejectTightLeaf (by decide +kernel) check149
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem split116 : tightNext 9 [v116] = [v117, v118, v119, v120, v121, v122, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, v136, v137, v138, v139, v140, v141, v142, v143, v144, v145, v146, v147, v148, v149] := by decide +kernel
theorem cert116 : TightNoLive 10 v116 := by
  apply rejectTightBranches (by decide +kernel) (by decide +kernel)
  intro w hw
  rw [split116] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert117
  · exact cert118
  · exact cert119
  · exact cert120
  · exact cert121
  · exact cert122
  · exact cert123
  · exact cert124
  · exact cert125
  · exact cert126
  · exact cert127
  · exact cert128
  · exact cert129
  · exact cert130
  · exact cert131
  · exact cert132
  · exact cert133
  · exact cert134
  · exact cert135
  · exact cert136
  · exact cert137
  · exact cert138
  · exact cert139
  · exact cert140
  · exact cert141
  · exact cert142
  · exact cert143
  · exact cert144
  · exact cert145
  · exact cert146
  · exact cert147
  · exact cert148
  · exact cert149

def v150 : List Sig := replayRoot (repAt 17)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check150 : solveTight 10 [v150] = false := by decide +kernel
theorem cert150 : TightNoLive 10 v150 := rejectTightLeaf (by decide +kernel) check150

def v151 : List Sig := replayRoot (repAt 18)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check151 : solveTight 10 [v151] = false := by decide +kernel
theorem cert151 : TightNoLive 10 v151 := rejectTightLeaf (by decide +kernel) check151
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed19 : permitted raw2 (replayRoot (repAt 19)) = false := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed20 : permitted raw2 (replayRoot (repAt 20)) = false := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed21 : permitted raw2 (replayRoot (repAt 21)) = false := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed22 : permitted raw2 (replayRoot (repAt 22)) = false := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed23 : permitted raw2 (replayRoot (repAt 23)) = false := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed24 : permitted raw2 (replayRoot (repAt 24)) = false := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed25 : permitted raw2 (replayRoot (repAt 25)) = false := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed26 : permitted raw2 (replayRoot (repAt 26)) = false := by decide +kernel

def v152 : List Sig := replayRoot (repAt 27)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem check152 : solveTight 10 [v152] = false := by decide +kernel
theorem cert152 : TightNoLive 10 v152 := rejectTightLeaf (by decide +kernel) check152
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed28 : permitted raw2 (replayRoot (repAt 28)) = false := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed29 : permitted raw2 (replayRoot (repAt 29)) = false := by decide +kernel

theorem reps_checked (i : Fin 30) : NoLive 10 (replayRoot (repAt i.val)) := by
  fin_cases i
  · exact rejectRep 0 (fun h => (Bool.false_ne_true (closed0.symm.trans h)).elim)
  · exact rejectRep 1 (fun _ => cert0)
  · exact rejectRep 2 (fun h => (Bool.false_ne_true (closed2.symm.trans h)).elim)
  · exact rejectRep 3 (fun h => (Bool.false_ne_true (closed3.symm.trans h)).elim)
  · exact rejectRep 4 (fun _ => cert1)
  · exact rejectRep 5 (fun h => (Bool.false_ne_true (closed5.symm.trans h)).elim)
  · exact rejectRep 6 (fun _ => cert41)
  · exact rejectRep 7 (fun h => (Bool.false_ne_true (closed7.symm.trans h)).elim)
  · exact rejectRep 8 (fun h => (Bool.false_ne_true (closed8.symm.trans h)).elim)
  · exact rejectRep 9 (fun _ => cert42)
  · exact rejectRep 10 (fun h => (Bool.false_ne_true (closed10.symm.trans h)).elim)
  · exact rejectRep 11 (fun _ => cert81)
  · exact rejectRep 12 (fun h => (Bool.false_ne_true (closed12.symm.trans h)).elim)
  · exact rejectRep 13 (fun _ => cert113)
  · exact rejectRep 14 (fun _ => cert114)
  · exact rejectRep 15 (fun _ => cert115)
  · exact rejectRep 16 (fun _ => cert116)
  · exact rejectRep 17 (fun _ => cert150)
  · exact rejectRep 18 (fun _ => cert151)
  · exact rejectRep 19 (fun h => (Bool.false_ne_true (closed19.symm.trans h)).elim)
  · exact rejectRep 20 (fun h => (Bool.false_ne_true (closed20.symm.trans h)).elim)
  · exact rejectRep 21 (fun h => (Bool.false_ne_true (closed21.symm.trans h)).elim)
  · exact rejectRep 22 (fun h => (Bool.false_ne_true (closed22.symm.trans h)).elim)
  · exact rejectRep 23 (fun h => (Bool.false_ne_true (closed23.symm.trans h)).elim)
  · exact rejectRep 24 (fun h => (Bool.false_ne_true (closed24.symm.trans h)).elim)
  · exact rejectRep 25 (fun h => (Bool.false_ne_true (closed25.symm.trans h)).elim)
  · exact rejectRep 26 (fun h => (Bool.false_ne_true (closed26.symm.trans h)).elim)
  · exact rejectRep 27 (fun _ => cert152)
  · exact rejectRep 28 (fun h => (Bool.false_ne_true (closed28.symm.trans h)).elim)
  · exact rejectRep 29 (fun h => (Bool.false_ne_true (closed29.symm.trans h)).elim)


theorem rejectAll
    (checked : ∀ i : Fin 30, NoLive 10 (replayRoot (repAt i.val))) : NoLive 11 raw2 := by
  apply rejectBranches (by decide +kernel) (by decide +kernel)
  intro w hw n hn hl
  rw [firstLevel] at hw
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hw
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
  have hlen : rootMoves.length = 122 := by decide +kernel
  let j : Fin 122 := ⟨i, hlen ▸ hi⟩
  have eq : rootAt j = m := (List.getD_eq_getElem rootMoves (0,0,false,false,false) hi).trans he
  have live := roots_have_rep j (show Live n 0 (replayRoot (rootAt j)).toFinset by rwa [eq])
  have hlen' : reps.length = 30 := by decide +kernel
  let r : Fin 30 := ⟨reprAt j, hlen' ▸ (orbit_checked j).2.2.1⟩
  exact checked r n hn live

theorem minimum (rejected : NoLive 11 raw2) (C : Circuit)
    (mono : PEqualNP.MetaComplexity.Monotone2 C) (correct : PEqualNP.Represents.Represents truth C) :
    14 ≤ C.size := by
  have legal : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    obtain ⟨op, arity⟩ := mono g hg
    refine ⟨?_, arity⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at op ⊢
    exact op.imp id Or.inl
  have nots : C.gates.countP (fun g => isNot g.op) = 0 := by
    apply List.countP_eq_zero.mpr
    intro g hg
    have op := (mono g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at op
    rcases op with h | h <;> simp [h, isNot]
  by_contra! hsmall
  obtain ⟨k,t,S,hk,hcount,live,sub⟩ := extract C.gates raw legal (circuit_target C legal correct)
  have ht : t = 0 := by omega
  subst t
  have eq := necessaryMonotone raw (by decide +kernel) live sub
  rw [← eq] at live
  obtain ⟨l,T,hcard,hlive,hsub⟩ := project_live (project pick) (project_target pick) (project_bin pick) live
  have keep : ∀ a ∈ T, a ∈ raw2 := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hsub ha)
    have hm : project pick v ∈ projectedRaw := by
      rw [← projected_data]
      exact List.mem_map_of_mem (List.mem_toFinset.mp hv)
    exact (postList _ hm).resolve_left (live_proper hlive _ ha).1
  have eq2 := necessaryMonotone raw2 (by decide +kernel) hlive keep
  have hsmall' : C.gates.length < 14 := hsmall
  have htight := two_zeros
  exact False.elim (rejected l (by omega) (eq2.symm ▸ hlive))

def ckt : Circuit := ⟨[⟨.or, [2, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [9, 16]⟩, ⟨.or, [4, 17]⟩, ⟨.and, [14, 18]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [20, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [19, 23]⟩, ⟨.or, [24, 6]⟩], 25⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [PEqualNP.MetaComplexity.NestedCover.gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega

theorem upperBound : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4047933913 (6 * i.val + j.val)) C := by
  exact ⟨ckt, fan, rb, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_124177__k14_aux

open PEqualNP.Outside.V_meta_124177__k14_aux in
theorem PEqualNP.Outside.V_meta_124177__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4047933913 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4047933913 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  exact ⟨upperBound, fun C hmono _ hRep =>
    minimum (rejectAll reps_checked) C hmono hRep⟩

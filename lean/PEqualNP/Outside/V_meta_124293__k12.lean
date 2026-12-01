import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124293__k12_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev B := BitVec 25
abbrev Sig := B × B
def top : B := BitVec.allOnes 25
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
  by_cases hi : i < 25
  · cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
      cases ht : decide (0<t) <;>
      simp only [sep,neg,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,ht] at h ⊢ <;> first | contradiction | decide | exact h
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 25 ≤ i)] at h

private lemma sep_binary (t d : Bool) (a b : Sig) (i : Nat)
    (h : (sep t (bin d a b)).getLsbD i = true) :
    (sep t a).getLsbD i = true ∨ (sep t b).getLsbD i = true := by
  by_cases hi : i < 25
  · cases t <;> cases d <;>
      cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
      cases hu : b.1.getLsbD i <;> cases hv : b.2.getLsbD i <;>
      simp only [sep,bin,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,hu,hv] at h ⊢ <;> first | contradiction | decide | exact h
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 25 ≤ i)] at h

private lemma sep_weaken (t : Nat) (a : Sig) (i : Nat) (hi : i < 25)
    (h : (sep (decide (0<t)) a).getLsbD i = true) : (sep true a).getLsbD i = true := by
  cases ht : decide (0<t) <;> cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
    simp only [sep,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,ht] at h ⊢ <;> first | contradiction | decide | exact h

private lemma live_sep {k t S} (h : Live k t S) (i : Nat) (hi : i < 25) :
    ∃ a ∈ S, (sep (decide (0<t)) a).getLsbD i = true := by
  induction h using liveInd with
  | stop =>
    refine ⟨target,by simp,?_⟩
    change (BitVec.allOnes 25 &&& ~~~(0 : B)).getLsbD i = true
    rw [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_allOnes (v := 25)] <;> simp [hi]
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

def bit (side : Bool) (i : Fin 25) (a : Sig) : Bool :=
  (if side then a.1 else a.2).getLsbD i.val

private lemma bit_zero (s i) : bit s i zero = false := by cases s <;> simp [bit,zero]
private lemma bit_one (s i) : bit s i one = true := by
  cases s <;> change (BitVec.allOnes 25).getLsbD i.val = true <;> rw [BitVec.getLsbD_allOnes] <;> simp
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
def sample {n : Nat} (raw : List Sig) (s : Bool) (i : Fin 25) (j : Fin n) := bit s i (raw.getD j.val zero)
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




def raw : List Sig := [(0x1000ff, 0x511111), (0x20ff00, 0x1222222), (0xf0000, 0x8ccccc), (0x400000, 0x0), (0x800000, 0x0), (0x1000000, 0x0), (0x100000f, 0x1266666), (0x100000, 0x0), (0x800ff0, 0x888888), (0x4ff000, 0x511111), (0x0, 0x0), (0x200000, 0x0)]

def rowIndex (s : Bool) (i : Fin 25) : ℕ :=
  if s then ([0, 0, 0, 0, 2, 2, 2, 2, 8, 8, 8, 8, 9, 9, 9, 9, 15, 15, 15, 15, 1, 11, 21, 26, 30] : List ℕ).getD i.val 0
  else ([3, 6, 12, 14, 3, 6, 12, 14, 3, 6, 12, 14, 3, 6, 12, 14, 3, 6, 12, 14, 3, 6, 3, 14, 6] : List ℕ).getD i.val 0


def rowLeft (s : Bool) (i : Fin 25) : Fin 6 := Fin.ofNat 6 (rowIndex s i / 6)
def rowRight (s : Bool) (i : Fin 25) : Fin 6 := Fin.ofNat 6 (rowIndex s i % 6)
def truth (i j : Fin 6) : Bool := Nat.testBit 8264911623 (6 * i.val + j.val)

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

def pickBit (pick : Fin 25 → Fin 25) (a : B) : B :=
  (BitVec.ofBoolListLE (List.ofFn fun i => a.getLsbD (pick i).val)).cast List.length_ofFn

private theorem pickBit_lsb (pick : Fin 25 → Fin 25) (a : B) (i : ℕ) (hi : i < 25) :
    (pickBit pick a).getLsbD i = a.getLsbD (pick ⟨i,hi⟩).val := by
  simp only [pickBit, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_true, Option.getD_some]

def project (pick : Bool → Fin 25 → Fin 25) (a : Sig) : Sig :=
  (pickBit (pick true) a.1, pickBit (pick false) a.2)

theorem project_target (pick : Bool → Fin 25 → Fin 25) : project pick target = target := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · change (pickBit (pick true) top).getLsbD i = top.getLsbD i
    rw [pickBit_lsb _ _ i hi]
    simp only [top, BitVec.getLsbD_allOnes, hi, (pick true ⟨i,hi⟩).isLt, decide_true]
  · change (pickBit (pick false) 0).getLsbD i = (0 : B).getLsbD i
    rw [pickBit_lsb _ _ i hi]
    change (0#25).getLsbD _ = (0#25).getLsbD _
    rw [BitVec.getLsbD_zero, BitVec.getLsbD_zero]

theorem project_bin (pick : Bool → Fin 25 → Fin 25) (d : Bool) (a b : Sig) :
    project pick (bin d a b) = bin d (project pick a) (project pick b) := by
  cases d <;> apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [bin, project, reduceCtorEq, ite_true, ite_false, pickBit_lsb, hi,
      BitVec.getLsbD_and, BitVec.getLsbD_or]




def pick (_ : Bool) (i : Fin 25) : Fin 25 := if i.val < 20 then i else 0

def projectedRaw : List Sig := [(0x1f000ff, 0x1f11111), (0xff00, 0x22222), (0xf0000, 0xccccc), (0x0, 0x0), (0x0, 0x0), (0x0, 0x0), (0x1f0000f, 0x66666), (0x0, 0x0), (0xff0, 0x88888), (0xff000, 0x1f11111), (0x0, 0x0), (0x0, 0x0)]

def raw2 : List Sig := [(0xff0, 0x88888), (0xff00, 0x22222), (0xf0000, 0xccccc), (0xff000, 0x1f11111), (0x1f0000f, 0x66666), (0x1f000ff, 0x1f11111)]


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem projected_data : raw.map (project pick) = projectedRaw := by decide +kernel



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



private lemma requiredInput (a : Sig) (missing : unionSep false (raw.erase a) ≠ top)
    {k S} (l : Live k 0 S) (hs : ∀ b ∈ S, b ∈ raw) : a ∈ S := by
  by_contra hn
  apply missing
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨b,hb,h⟩ := live_sep l i hi
  have ba : b ≠ a := fun he => hn (he ▸ hb)
  have hm := (List.mem_erase_of_ne ba).mpr (hs _ hb)
  have eq := (mem_unionSep false _ _).mpr ⟨b,hm,by simpa using h⟩
  simpa only [top, BitVec.getLsbD_allOnes, hi, decide_true] using eq

def absent : List Sig := [raw.getD 7 zero, raw.getD 11 zero, raw.getD 3 zero, raw.getD 4 zero, raw.getD 5 zero]

theorem absent_card : absent.toFinset.card = 5 := by decide +kernel

theorem absent_checked : absent.all (fun a => (unionSep false (raw.erase a) != top) &&
    (project pick a == zero)) = true := by decide +kernel

theorem lost_five {k S} (l : Live k 0 S) (hs : ∀ b ∈ S, b ∈ raw) :
    5 ≤ zeros (project pick) S := by
  rw [← absent_card]
  apply Finset.card_le_card
  intro a ha
  have hx := List.all_eq_true.mp absent_checked a (List.mem_toFinset.mp ha)
  have missing : unionSep false (raw.erase a) ≠ top := by
    simpa using (Bool.and_eq_true_iff.mp hx).1
  have hz : project pick a = zero := by
    simpa using (Bool.and_eq_true_iff.mp hx).2
  exact Finset.mem_filter.mpr ⟨requiredInput a missing l hs, hz⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem smallCheck : solveLevels 6 [raw2] = false := by decide +kernel

theorem rootCert : NoLive 6 raw2 := rejectLeaf (by decide +kernel) smallCheck


theorem minimum (rejected : NoLive 6 raw2) (C : Circuit)
    (mono : PEqualNP.MetaComplexity.Monotone2 C) (correct : PEqualNP.Represents.Represents truth C) :
    12 ≤ C.size := by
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
  have htight := lost_five live sub
  obtain ⟨l,T,hcard,hlive,hsub⟩ := project_live (project pick) (project_target pick) (project_bin pick) live
  have keep : ∀ a ∈ T, a ∈ raw2 := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hsub ha)
    have hm : project pick v ∈ projectedRaw := by
      rw [← projected_data]
      exact List.mem_map_of_mem (sub _ hv)
    exact (postList _ hm).resolve_left (live_proper hlive _ ha).1
  have eq2 := necessaryMonotone raw2 (by decide +kernel) hlive keep
  have hsmall' : C.gates.length < 12 := hsmall
  exact False.elim (rejected l (by omega) (eq2.symm ▸ hlive))



def upperCircuit : Circuit :=
  ⟨[⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [3, 13]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.or, [13, 18]⟩,
    ⟨GateOp.and, [14, 19]⟩,
    ⟨GateOp.or, [11, 18]⟩,
    ⟨GateOp.and, [17, 21]⟩,
    ⟨GateOp.or, [22, 20]⟩], 23⟩


theorem upperBound : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8264911623 (6 * i.val + j.val)) C := by
  refine ⟨upperCircuit, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, upperCircuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_124293__k12_aux
open PEqualNP.Outside.V_meta_124293__k12_aux in
theorem PEqualNP.Outside.V_meta_124293__k12 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8264911623 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8264911623 (6 * i.val + j.val)) C →
  12 ≤ C.size)) := by
  exact ⟨upperBound, fun C mono _ represents => minimum rootCert C mono represents⟩

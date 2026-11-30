import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98167

namespace TwoOutputNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity


abbrev Gate4 := Bool × BitVec 4 × BitVec 4

def read {α : Type} (zero one : α) (w : List α) (i : BitVec 4) : α :=
  if i = 14 then zero else if i = 15 then one else w.getD i.toNat zero

def step {α : Type} (zero one : α) (op : Bool → α → α → α)
    (w : List α) (g : Gate4) : List α :=
  w ++ [op g.1 (read zero one w g.2.1) (read zero one w g.2.2)]

def boolOp (isOr a b : Bool) : Bool := if isOr then a || b else a && b

def packedOp (isOr : Bool) (a b : BitVec 64) : BitVec 64 :=
  if isOr then a ||| b else a &&& b

def wireIndex (available i : Nat) : BitVec 4 :=
  if i < available then BitVec.ofNat 4 i else 14

def isOr : GateOp → Bool
  | .or => true
  | _ => false

def encodeGate (available : Nat) (g : Gate) : Gate4 :=
  let ors := isOr g.op
  match g.inputs with
  | [] => let i : BitVec 4 := if ors then 14 else 15; (ors, i, i)
  | [a] => (ors, wireIndex available a, wireIndex available a)
  | a :: b :: _ => (ors, wireIndex available a, wireIndex available b)

def encodeList (available : Nat) : List Gate → List Gate4
  | [] => []
  | g :: gs => encodeGate available g :: encodeList (available + 1) gs

def padded (C : Circuit) : List Gate4 :=
  encodeList 6 C.gates ++ List.replicate (8 - C.size) (false, 14, 14)

def outputIndex (C : Circuit) (i : Nat) : BitVec 4 := wireIndex (6 + C.size) i

private theorem encodeList_length (n : Nat) (gs : List Gate) :
    (encodeList n gs).length = gs.length := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih => simp [encodeList, ih]

theorem padded_length (C : Circuit) (h : C.size ≤ 8) : (padded C).length = 8 := by
  simp only [padded, List.length_append, encodeList_length, List.length_replicate]
  change C.size + (8 - C.size) = 8
  omega

def slot (C : Circuit) (i : Fin 8) : Gate4 := (padded C).getD i.val (false, 14, 14)

theorem padded_eq_ofFn (C : Circuit) (h : C.size ≤ 8) : List.ofFn (slot C) = padded C := by
  apply List.ext_getElem
  · simp [padded_length C h]
  · intro j _ hj
    rw [List.getElem_ofFn]
    simp only [slot, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

private theorem short_toNat (i : Nat) (h : i < 14) : (BitVec.ofNat 4 i).toNat = i := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 16)]

private theorem read_ofNat {α : Type} (zero one : α) (w : List α) (i : Nat)
    (hi : i < 14) : read zero one w (BitVec.ofNat 4 i) = w.getD i zero := by
  have hval := short_toNat i hi
  have h14 : BitVec.ofNat 4 i ≠ 14 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [hval] at this
    change i = 14 at this
    omega
  have h15 : BitVec.ofNat 4 i ≠ 15 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [hval] at this
    change i = 15 at this
    omega
  simp only [read, h14, h15, ite_false, hval]

private theorem read_index {α : Type} (zero one : α) (w : List α) (i : Nat)
    (hw : w.length ≤ 14) : read zero one w (wireIndex w.length i) = w.getD i zero := by
  by_cases hi : i < w.length
  · simp only [wireIndex, hi, ite_true]
    exact read_ofNat _ _ _ _ (by omega)
  · simp [read, wireIndex, hi, List.getD_eq_getElem?_getD]

def originalStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem encoded_step (w : List Bool) (g : Gate) (hw : w.length ≤ 14)
    (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) :
    step false true boolOp w (encodeGate w.length g) = originalStep w g := by
  obtain ⟨op, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl
  all_goals
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · rfl
    · simp [encodeGate, isOr, step, boolOp, originalStep, GateOp.eval, read_index _ _ _ _ hw]
    · simp [encodeGate, isOr, step, boolOp, originalStep, GateOp.eval, read_index _ _ _ _ hw]
    · simp at hlen

private theorem encoded_fold (w : List Bool) (gs : List Gate)
    (bound : w.length + gs.length ≤ 14)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (encodeList w.length gs).foldl (step false true boolOp) w = gs.foldl originalStep w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
      have h := legal g (by simp)
      have hlen : (originalStep w g).length = w.length + 1 := by simp [originalStep]
      simp only [encodeList, List.foldl_cons]
      rw [encoded_step _ _ (by simpa using (show w.length ≤ 14 by simp at bound; omega)) h.1 h.2]
      rw [← hlen]
      exact ih _ (by simp at bound; rw [hlen]; omega) (fun g hg => legal g (by simp [hg]))

private theorem original_length (w : List Bool) (gs : List Gate) :
    (gs.foldl originalStep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [ih, originalStep, Nat.add_comm, Nat.add_left_comm]

private theorem step_fold_prefix {α : Type} (zero one : α) (op : Bool → α → α → α)
    (w : List α) (gs : List Gate4) : ∃ tail, gs.foldl (step zero one op) w = w ++ tail := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
      obtain ⟨t, ht⟩ := ih (step zero one op w g)
      exact ⟨[_] ++ t, by simpa [step, List.append_assoc] using ht⟩

private theorem padded_read {α : Type} (zero one : α) (w tail : List α) (z : Nat)
    (hw : w.length ≤ 14) : read zero one (w ++ tail) (wireIndex w.length z) = w.getD z zero := by
  by_cases hz : z < w.length
  · simp only [wireIndex, hz, ite_true, read_ofNat _ _ _ _ (by omega : z < 14)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hz]
  · simp [read, wireIndex, hz, List.getD_eq_getElem?_getD]

theorem normalized_read (C : Circuit) (h : Monotone2 C) (hc : C.size ≤ 8)
    (input : List Bool) (hi : input.length = 6) (z : Nat) :
    read false true ((padded C).foldl (step false true boolOp) input) (outputIndex C z) =
      (C.wires input).getD z false := by
  simp only [padded, List.foldl_append, outputIndex]
  have hp := encoded_fold input C.gates (by rw [hi]; change 6 + C.size ≤ 14; omega) h
  rw [hi] at hp
  rw [hp]
  have hl : (C.gates.foldl originalStep input).length = 6 + C.size := by rw [original_length, hi]; rfl
  rw [← hl]
  obtain ⟨tail, ht⟩ := step_fold_prefix false true boolOp (C.gates.foldl originalStep input)
    (List.replicate (8 - C.size) (false, 14, 14))
  rw [ht]
  apply padded_read
  rw [hl]
  omega


def packedInputs : List (BitVec 64) :=
  [0xAAAAAAAAAAAAAAAA, 0xCCCCCCCCCCCCCCCC, 0xF0F0F0F0F0F0F0F0,
   0xFF00FF00FF00FF00, 0xFFFF0000FFFF0000, 0xFFFFFFFF00000000]

def rowInput (row : Fin 64) : List Bool :=
  List.ofFn (fun i : Fin 6 => row.val.testBit i.val)

theorem tableIndex_row (row : Fin 64) :
    tableIndex (fun i : Fin 6 => row.val.testBit i.val) = row.val := by
  have h : ∀ r : Fin 64, tableIndex (fun i : Fin 6 => r.val.testBit i.val) = r.val := by
    decide +kernel
  exact h row

def bit (row : Fin 64) (a : BitVec 64) : Bool := a.getLsbD row.val

def packedWires (gates : List Gate4) : List (BitVec 64) :=
  gates.foldl (step 0 (BitVec.allOnes 64) packedOp) packedInputs

def packedResult (gates : List Gate4) (o : BitVec 4) : BitVec 64 :=
  read 0 (BitVec.allOnes 64) (packedWires gates) o

private theorem bit_one (i : Fin 64) : bit i (BitVec.allOnes 64) = true := by
  unfold bit
  rw [BitVec.getLsbD_allOnes]
  simp [i.isLt]

private theorem bit_zero (i : Fin 64) : bit i 0 = false := by simp [bit]

private theorem bit_read (i : Fin 64) (w : List (BitVec 64)) (j : BitVec 4) :
    bit i (read 0 (BitVec.allOnes 64) w j) = read false true (w.map (bit i)) j := by
  by_cases h14 : j = 14
  · simp only [read, h14, ite_true, bit_zero]
  by_cases h15 : j = 15
  · have h1514 : (15 : BitVec 4) ≠ 14 := by decide
    simp only [read, h15, h1514, ite_false, ite_true, bit_one]
  simp only [read, h14, h15, ite_false, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j.toNat]?
  · exact bit_zero i
  · rfl

private theorem bit_op (i : Fin 64) (d : Bool) (a b : BitVec 64) :
    bit i (packedOp d a b) = boolOp d (bit i a) (bit i b) := by
  cases d <;> simp [bit, packedOp, boolOp]

private theorem packed_fold_bits (gates : List Gate4) (w : List (BitVec 64)) (i : Fin 64) :
    (gates.foldl (step 0 (BitVec.allOnes 64) packedOp) w).map (bit i) =
      gates.foldl (step false true boolOp) (w.map (bit i)) := by
  induction gates generalizing w with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.foldl_cons, ih, step, List.map_append, List.map_singleton, bit_op, bit_read]

private theorem packedInputs_rows (i : Fin 64) : packedInputs.map (bit i) = rowInput i := by
  have h : ∀ j : Fin 64, packedInputs.map (bit j) = rowInput j := by decide +kernel
  exact h i

theorem packed_read (C : Circuit) (h : Monotone2 C) (hc : C.size ≤ 8)
    (z : Nat) (row : Fin 64) :
    bit row (packedResult (padded C) (outputIndex C z)) =
      (C.wires (rowInput row)).getD z false := by
  rw [packedResult, bit_read, packedWires, packed_fold_bits, packedInputs_rows]
  apply normalized_read C h hc
  simp [rowInput]

theorem packed_matches (C : Circuit) (h : Monotone2 C) (hc : C.size ≤ 8)
    (z : Nat) (expected : BitVec 64)
    (heval : ∀ row : Fin 64, (C.wires (rowInput row)).getD z false = bit row expected) :
    packedResult (padded C) (outputIndex C z) = expected := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (packed_read C h hc z ⟨i, hi⟩).trans (heval ⟨i, hi⟩)

theorem packed_two_outputs (C : Circuit) (h : Monotone2 C) (hc : C.size ≤ 8) (z : Nat) :
    ∃ program : List Gate4, program.length = 8 ∧ ∃ a b : BitVec 4,
      ∀ row : Fin 64,
        bit row (packedResult program a) = C.eval (rowInput row) ∧
        bit row (packedResult program b) = (C.wires (rowInput row)).getD z false := by
  exact ⟨padded C, padded_length C hc, outputIndex C C.output, outputIndex C z,
    fun row => ⟨packed_read C h hc C.output row, packed_read C h hc z row⟩⟩


def NativeCone (C : Circuit) (z avoid : Nat) (S : Set Nat) : Prop :=
  z ∈ S ∧ avoid ∉ S ∧
    ∀ (j : Nat) (g : Gate), C.gates[j]? = some g → 6 + j ∈ S →
      ∀ i ∈ g.inputs, i < 6 + j → i ∈ S


def PackedCone (program : List Gate4) (z avoid : BitVec 4) (T : Set (BitVec 4)) : Prop :=
  z ∈ T ∧ avoid ∉ T ∧
    ∀ (j : Fin 8) (g : Gate4), program[j.val]? = some g →
      BitVec.ofNat 4 (6 + j.val) ∈ T → g.2.1 ∈ T ∧ g.2.2 ∈ T

def packedConeSet (C : Circuit) (S : Set Nat) : Set (BitVec 4) :=
  {i | i.toNat = 14 ∨ i.toNat = 15 ∨ (i.toNat < 6 + C.size ∧ i.toNat ∈ S)}

private theorem cone_ofNat (C : Circuit) (S : Set Nat) (i : Nat) (hi : i < 14) :
    BitVec.ofNat 4 i ∈ packedConeSet C S ↔ i < 6 + C.size ∧ i ∈ S := by
  simp only [packedConeSet, Set.mem_ofPred_eq, short_toNat i hi,
    ne_of_lt hi, show i ≠ 15 by omega, false_or]

private theorem coerce_get (n : Nat) (gs : List Gate) (j : Nat) :
    (encodeList n gs)[j]? = (gs[j]?).map (encodeGate (n + j)) := by
  induction gs generalizing n j with
  | nil => simp [encodeList]
  | cons g gs ih =>
      cases j with
      | zero => simp [encodeList]
      | succ j => simp [encodeList, ih, Nat.add_comm, Nat.add_left_comm]

private theorem encoded_operands (T : Set (BitVec 4)) (n : Nat) (g : Gate)
    (hz : (14 : BitVec 4) ∈ T) (ho : (15 : BitVec 4) ∈ T)
    (h : ∀ i ∈ g.inputs, wireIndex n i ∈ T) :
    (encodeGate n g).2.1 ∈ T ∧ (encodeGate n g).2.2 ∈ T := by
  cases hl : g.inputs with
  | nil =>
      cases hd : isOr g.op
      · exact ⟨by simpa only [encodeGate, hl, hd, Bool.false_eq_true, ite_false] using ho,
               by simpa only [encodeGate, hl, hd, Bool.false_eq_true, ite_false] using ho⟩
      · exact ⟨by simpa only [encodeGate, hl, hd, ite_true] using hz,
               by simpa only [encodeGate, hl, hd, ite_true] using hz⟩
  | cons a l =>
      have ha := h a (by simp [hl])
      cases l with
      | nil => exact ⟨by simpa only [encodeGate, hl] using ha,
                     by simpa only [encodeGate, hl] using ha⟩
      | cons b l =>
          have hb := h b (by simp [hl])
          exact ⟨by simpa only [encodeGate, hl] using ha,
                 by simpa only [encodeGate, hl] using hb⟩

theorem preserve_cone (C : Circuit) (hc : C.size ≤ 8) (z avoid : Nat)
    (ha : avoid < 6) (S : Set Nat) (hs : NativeCone C z avoid S) :
    PackedCone (padded C) (outputIndex C z) (BitVec.ofNat 4 avoid) (packedConeSet C S) := by
  have hz : (14 : BitVec 4) ∈ packedConeSet C S := Or.inl rfl
  have ho : (15 : BitVec 4) ∈ packedConeSet C S := Or.inr (Or.inl rfl)
  have hshort (i : Nat) (hi : i < 6 + C.size) : i < 14 := by omega
  refine ⟨?_, ?_, ?_⟩
  · unfold outputIndex wireIndex
    split
    · rename_i hi
      exact (cone_ofNat C S z (hshort z hi)).mpr ⟨hi, hs.1⟩
    · exact hz
  · intro hm
    exact hs.2.1 ((cone_ofNat C S avoid (by omega)).mp hm).2
  · intro j g hg hm
    obtain ⟨hj, hmem⟩ := (cone_ofNat C S (6 + j.val) (by have := j.isLt; omega)).mp hm
    have hgate : j.val < C.gates.length := by change j.val < C.size; omega
    have hj' : j.val < (encodeList 6 C.gates).length := by simpa only [encodeList_length] using hgate
    simp only [padded, List.getElem?_append_left hj', coerce_get] at hg
    cases horig : C.gates[j.val]? with
    | none => simp [horig] at hg
    | some q =>
        have eq : encodeGate (6 + j.val) q = g := by simpa [horig] using hg
        rw [← eq]
        apply encoded_operands _ _ _ hz ho
        intro i hi
        unfold wireIndex
        split
        · rename_i hvalid
          have hib : i < 6 + C.size := by omega
          exact (cone_ofNat C S i (hshort i hib)).mpr ⟨hib, hs.2.2 j.val q horig hmem i hi hvalid⟩
        · exact hz

theorem packed_two_outputs_with_cone (C : Circuit) (h : Monotone2 C) (hc : C.size ≤ 8)
    (z avoid : Nat) (ha : avoid < 6) (S : Set Nat) (hs : NativeCone C z avoid S) :
    ∃ program : List Gate4, program.length = 8 ∧ ∃ a b : BitVec 4,
      (∃ T, PackedCone program b (BitVec.ofNat 4 avoid) T) ∧
      ∀ row : Fin 64,
        bit row (packedResult program a) = C.eval (rowInput row) ∧
        bit row (packedResult program b) = (C.wires (rowInput row)).getD z false := by
  exact ⟨padded C, padded_length C hc, outputIndex C C.output, outputIndex C z,
    ⟨packedConeSet C S, preserve_cone C hc z avoid ha S hs⟩,
    fun row => ⟨packed_read C h hc C.output row, packed_read C h hc z row⟩⟩

end TwoOutputNormalization

namespace TwoOutputCNF

def known (j r k : Nat) : Option Bool :=
  if k = 14 then some false else if k = 15 then some true
  else if k < 6 then some (r.testBit k) else if k < 6 + j then none else some false

end TwoOutputCNF

namespace TwoOutputCNF
open TwoOutputNormalization PEqualNP.Defs.LratEncoding

def pick (program : List Gate4) (j : Nat) : Gate4 := program.getD j (false, 14, 14)

def arg (e : Bool) (g : Gate4) : BitVec 4 := if e then g.2.2 else g.2.1

def prefixWires (program : List Gate4) (j : Nat) : List (BitVec 64) :=
  (program.take j).foldl (step 0 (BitVec.allOnes 64) packedOp) packedInputs

def gateBit (program : List Gate4) (j r : Nat) : Bool :=
  (packedResult program (BitVec.ofNat 4 (6 + j))).getLsbD r

def wireBit (program : List Gate4) (j r k : Nat) : Bool :=
  (known j r k).getD (gateBit program (k - 6) r)

private theorem code_toNat (k : Nat) (hk : k < 16) : (BitVec.ofNat 4 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 16)]

private theorem read_wire (w : List (BitVec 64)) (k : Nat) (hk : k < 14) :
    read 0 (BitVec.allOnes 64) w (BitVec.ofNat 4 k) = w.getD k 0 := by
  have h := code_toNat k (by omega)
  have h14 : BitVec.ofNat 4 k ≠ 14 := by
    intro he
    have he' := congrArg BitVec.toNat he
    rw [h] at he'
    change k = 14 at he'
    omega
  have h15 : BitVec.ofNat 4 k ≠ 15 := by
    intro he
    have he' := congrArg BitVec.toNat he
    rw [h] at he'
    change k = 15 at he'
    omega
  simp only [TwoOutputNormalization.read, h14, h15, ite_false, h]

private theorem fold_length (p : List Gate4) (w : List (BitVec 64)) :
    (p.foldl (step 0 (BitVec.allOnes 64) packedOp) w).length = w.length + p.length := by
  induction p generalizing w with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, ih, step, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem fold_prefix (p : List Gate4) (w : List (BitVec 64)) :
    ∃ tail, p.foldl (step 0 (BitVec.allOnes 64) packedOp) w = w ++ tail := by
  induction p generalizing w with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
      obtain ⟨t, ht⟩ := ih (step 0 (BitVec.allOnes 64) packedOp w g)
      exact ⟨[_] ++ t, by simpa [step, List.append_assoc] using ht⟩

private theorem prefix_len (p : List Gate4) (j : Nat) (h : j ≤ p.length) :
    (prefixWires p j).length = 6 + j := by
  simp only [prefixWires, fold_length, List.length_take, Nat.min_eq_left h]
  rfl

private theorem prefix_extend (p : List Gate4) (i j : Nat) (h : i ≤ j) :
    ∃ tail, prefixWires p j = prefixWires p i ++ tail := by
  have ht : (p.take j).take i = p.take i := by
    simp [List.take_take, Nat.min_eq_left h]
  obtain ⟨t, he⟩ := fold_prefix ((p.take j).drop i) (prefixWires p i)
  refine ⟨t, ?_⟩
  unfold prefixWires
  nth_rewrite 1 [← List.take_append_drop i (p.take j)]
  rw [List.foldl_append, ht]
  exact he

private theorem prefix_get (p : List Gate4) (i j k : Nat) (h : i ≤ j)
    (hk : k < (prefixWires p i).length) : (prefixWires p j).getD k 0 = (prefixWires p i).getD k 0 := by
  obtain ⟨tail, ht⟩ := prefix_extend p i j h
  rw [ht]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem prefix_full (p : List Gate4) (h : p.length = 8) : prefixWires p 8 = packedWires p := by
  have hp : p.take 8 = p := by rw [← h]; exact List.take_length
  rw [prefixWires, hp]
  rfl

private theorem prefix_next (p : List Gate4) (j : Nat) (h : j < p.length) :
    prefixWires p (j+1) = step 0 (BitVec.allOnes 64) packedOp (prefixWires p j) (pick p j) := by
  rw [prefixWires, List.take_succ_eq_append_getElem h, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, pick, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h, Option.getD_some, prefixWires]

private theorem input_bit (r : Fin 64) (i : Fin 6) :
    (packedInputs.getD i.val 0).getLsbD r.val = r.val.testBit i.val := by
  have h : ∀ (r : Fin 64) (i : Fin 6),
    (packedInputs.getD i.val 0).getLsbD r.val = r.val.testBit i.val := by decide +kernel
  exact h r i

theorem wireBit_read (p : List Gate4) (h : p.length = 8) (j r k : Nat)
    (hj : j ≤ 8) (hr : r < 64) (hk : k < 16) :
    wireBit p j r k = (read 0 (BitVec.allOnes 64) (prefixWires p j) (BitVec.ofNat 4 k)).getLsbD r := by
  have hlen := prefix_len p j (by omega)
  by_cases hz : k = 14
  · subst k
    change false = (read 0 (BitVec.allOnes 64) (prefixWires p j) (14 : BitVec 4)).getLsbD r
    rw [TwoOutputNormalization.read]
    simp
  by_cases hone : k = 15
  · subst k
    have hne : (15 : BitVec 4) ≠ 14 := by decide
    change true = (read 0 (BitVec.allOnes 64) (prefixWires p j) (15 : BitVec 4)).getLsbD r
    simp only [TwoOutputNormalization.read, hne, ite_false, ite_true, BitVec.getLsbD_allOnes, hr, decide_true]
  have h14 : k < 14 := by omega
  rw [read_wire _ _ h14]
  by_cases hi : k < 6
  · have hk' : k < (prefixWires p 0).length := by simp [prefixWires, packedInputs]; omega
    rw [prefix_get p 0 j k (by omega) hk']
    simpa only [wireBit, known, hz, hone, hi, ite_false, ite_true, Option.getD_some,
      prefixWires, List.take_zero, List.foldl_nil] using (input_bit ⟨r, hr⟩ ⟨k, hi⟩).symm
  by_cases hp : k < 6 + j
  · have he : 6 + (k-6) = k := by omega
    simp only [wireBit, known, hz, hone, hi, hp, ite_false, ite_true, Option.getD_none, gateBit, he,
      packedResult, read_wire _ _ h14]
    rw [← prefix_full p h, prefix_get p j 8 k hj (by omega)]
  · have hnone : (prefixWires p j)[k]? = none := List.getElem?_eq_none (by omega)
    simp only [wireBit, known, hz, hone, hi, hp, ite_false, Option.getD_some,
      List.getD_eq_getElem?_getD, hnone, Option.getD_none]
    simp

theorem gateBit_eval (p : List Gate4) (h : p.length = 8) (j r : Nat) (hj : j < 8) (hr : r < 64) :
    gateBit p j r = boolOp (pick p j).1
      (wireBit p j r (arg false (pick p j)).toNat)
      (wireBit p j r (arg true (pick p j)).toNat) := by
  have h14 : 6 + j < 14 := by omega
  have hlen := prefix_len p j (by omega)
  have ha := (arg false (pick p j)).isLt
  have hb := (arg true (pick p j)).isLt
  rw [wireBit_read p h j r _ (by omega) hr (by simpa using ha),
    wireBit_read p h j r _ (by omega) hr (by simpa using hb)]
  simp only [BitVec.ofNat_toNat, arg, Bool.false_eq_true, ite_false, ite_true]
  unfold gateBit packedResult
  rw [read_wire _ _ h14, ← prefix_full p h,
    prefix_get p (j+1) 8 (6+j) (by omega) (by rw [prefix_len p (j+1) (by omega)]; omega),
    prefix_next p j (by omega)]
  simp only [step, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (prefixWires p j).length ≤ 6+j),
    hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  cases (pick p j).1 <;> simp [packedOp, boolOp]

theorem outputBit (p : List Gate4) (h : p.length = 8) (o : BitVec 4) (r : Nat) (hr : r < 64) :
    wireBit p 8 r o.toNat = (packedResult p o).getLsbD r := by
  rw [wireBit_read p h 8 r _ (by omega) hr (by simpa using o.isLt),
    BitVec.ofNat_toNat, prefix_full p h, packedResult]
  simp

end TwoOutputCNF

namespace TwoOutputSplit
open TwoOutputNormalization TwoOutputCNF

def labels : List Nat := List.range 8
def base : List Nat := List.range 6 ++ [14, 15]
def cleanBase (avoid : Fin 6) : List Nat := base.filter (· != avoid.val)
def dest (j : Nat) : Nat := 6 + j

def effective (j k : Nat) : Nat := if k < dest j ∨ 14 ≤ k then k else 14
def input (p : List Gate4) (j : Nat) (side : Bool) : Nat :=
  effective j (arg side (pick p j)).toNat

def marked (S : Set (BitVec 4)) [DecidablePred (· ∈ S)] (j : Nat) : Bool :=
  decide (BitVec.ofNat 4 (dest j) ∈ S)

def inside (S : Set (BitVec 4)) [DecidablePred (· ∈ S)] : List Nat := labels.filter (marked S)
def outside (S : Set (BitVec 4)) [DecidablePred (· ∈ S)] : List Nat := labels.filter (fun j => !marked S j)


inductive Plan (p : List Gate4) : List Nat → List Nat → Prop
  | nil (start : List Nat) : Plan p start []
  | cons {start : List Nat} {j : Nat} {rest : List Nat}
      (sources : ∀ e : Bool, input p j e ∈ start)
      (tail : Plan p (dest j :: start) rest) : Plan p start (j :: rest)

def allAvailable (start order : List Nat) : List Nat := order.reverse.map dest ++ start

private theorem mem_base_iff (i : Nat) : i ∈ base ↔ i < 6 ∨ i = 14 ∨ i = 15 := by
  simp [base]

private theorem mem_labels_iff (j : Nat) : j ∈ labels ↔ j < 8 := List.mem_range

private theorem mem_in (S : Set (BitVec 4)) [DecidablePred (· ∈ S)] (j : Nat) :
    j ∈ inside S ↔ j < 8 ∧ BitVec.ofNat 4 (dest j) ∈ S := by
  simp [inside, marked, labels]

private theorem mem_out (S : Set (BitVec 4)) [DecidablePred (· ∈ S)] (j : Nat) :
    j ∈ outside S ↔ j < 8 ∧ BitVec.ofNat 4 (dest j) ∉ S := by
  simp [outside, marked, labels]

theorem budget (S : Set (BitVec 4)) [DecidablePred (· ∈ S)] :
    (inside S ++ outside S).Perm labels := List.filter_append_perm (marked S) labels

theorem budget_length (S : Set (BitVec 4)) [DecidablePred (· ∈ S)] :
    (inside S).length + (outside S).length = 8 := by
  have hl := (budget S).length_eq
  simpa [labels] using hl

private theorem input_cases (p : List Gate4) (j : Nat) (e : Bool) :
    input p j e ∈ base ∨ ∃ i < j, input p j e = dest i := by
  let k := (arg e (pick p j)).toNat
  have hk : k < 16 := by simpa [k] using (arg e (pick p j)).isLt
  change effective j k ∈ base ∨ ∃ i < j, effective j k = dest i
  by_cases he : k < dest j ∨ 14 ≤ k
  · simp only [effective, he, ite_true]
    by_cases hbase : k ∈ base
    · exact Or.inl hbase
    · rw [mem_base_iff] at hbase
      have h6 : 6 ≤ k := by omega
      have h14 : k < 14 := by omega
      have hlt : k < dest j := he.resolve_right (by omega)
      exact Or.inr ⟨k-6, by unfold dest at hlt; omega, by unfold dest; omega⟩
  · exact Or.inl (by simp [effective, he, base])

private theorem input_noread {p : List Gate4} {j i : Nat} (hji : j ≤ i)
    (e : Bool) (hi : i < 8) : input p j e ≠ dest i := by
  rcases input_cases p j e with hb | ⟨k, hk, he⟩
  · rw [mem_base_iff] at hb
    unfold dest
    omega
  · unfold dest at he ⊢
    omega

private theorem pick_mem (p : List Gate4) (j : Nat) (h : j < p.length) :
    p[j]? = some (pick p j) := by
  simp only [pick, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem closed_input (p : List Gate4) (hp : p.length = 8) (S : Set (BitVec 4))
    (z a : BitVec 4) (hS : PackedCone p z a S)
    (j : Nat) (hj : j < 8) (hm : BitVec.ofNat 4 (dest j) ∈ S) (e : Bool)
    (hs : input p j e < 14) : BitVec.ofNat 4 (input p j e) ∈ S := by
  obtain ⟨hl, hr⟩ := hS.2.2 ⟨j, hj⟩ (pick p j) (pick_mem p j (by omega)) hm
  let k := (arg e (pick p j)).toNat
  have he : k < dest j ∨ 14 ≤ k := by
    by_contra hne
    change effective j k < 14 at hs
    simp [effective, hne] at hs
  change BitVec.ofNat 4 (effective j k) ∈ S
  simp only [effective, he, ite_true, k, BitVec.ofNat_toNat]
  cases e
  · simpa [arg] using hl
  · simpa [arg] using hr

private theorem pairwise_range : List.Pairwise (· < ·) labels := by decide +kernel

private theorem plan_from_order (p : List Gate4) (start order : List Nat)
    (pair : List.Pairwise (fun j i => ∀ e : Bool, input p j e ≠ dest i) order)
    (self : ∀ j ∈ order, ∀ e : Bool, input p j e ≠ dest j)
    (cover : ∀ j ∈ order, ∀ e : Bool, input p j e ∈ start ∨ ∃ i ∈ order, input p j e = dest i) :
    Plan p start order := by
  induction order generalizing start with
  | nil => exact Plan.nil _
  | cons j rest ih =>
      obtain ⟨hpair, htail⟩ := List.pairwise_cons.mp pair
      apply Plan.cons
      · intro e
        rcases cover j (by simp) e with h | ⟨i, hi, he⟩
        · exact h
        rw [List.mem_cons] at hi
        rcases hi with heq | hi
        · exact (self j (by simp) e (by simpa [heq] using he)).elim
        · exact (hpair i hi e he).elim
      · apply ih _ htail (fun i hi e => self i (by simp [hi]) e)
        intro i hi e
        rcases cover i (by simp [hi]) e with h | ⟨k, hk, he⟩
        · exact Or.inl (by simp [h])
        rw [List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact Or.inl (by simp [he])
        · exact Or.inr ⟨k, hk, he⟩

private theorem filtered_pairwise (p : List Gate4) (mark : Nat → Bool) :
    List.Pairwise (fun j i => ∀ e : Bool, input p j e ≠ dest i) (labels.filter mark) := by
  apply (pairwise_range.filter mark).imp_of_mem
  intro j i _ hi hlt e
  exact input_noread (by omega) e ((mem_labels_iff i).mp (List.mem_of_mem_filter hi))

theorem inside_plan (p : List Gate4) (hp : p.length = 8) (o : BitVec 4) (avoid : Fin 6)
    (S : Set (BitVec 4)) [DecidablePred (· ∈ S)] (hS : PackedCone p o (BitVec.ofNat 4 avoid.val) S) :
    Plan p (cleanBase avoid) (inside S) := by
  apply plan_from_order
  · exact filtered_pairwise p _
  · intro j hj e
    have h := (mem_in S j).mp hj |>.1
    exact input_noread (by omega) e h
  · intro j hj e
    obtain ⟨hj, hm⟩ := (mem_in S j).mp hj
    rcases input_cases p j e with hb | ⟨i, hi, he⟩
    · apply Or.inl
      have hn : input p j e ≠ avoid.val := by
        intro he
        have hab : input p j e < 14 := by have := avoid.isLt; omega
        have hm := closed_input p hp S o _ hS j hj hm e hab
        rw [he] at hm
        exact hS.2.1 hm
      simp [cleanBase, hb, hn]
    · apply Or.inr
      have hmem := closed_input p hp S o _ hS j hj hm e (by unfold dest at he; omega)
      rw [he] at hmem
      exact ⟨i, (mem_in S i).mpr ⟨by omega, hmem⟩, he⟩

theorem outside_plan (p : List Gate4) (S : Set (BitVec 4)) [DecidablePred (· ∈ S)] :
    Plan p (allAvailable base (inside S)) (outside S) := by
  apply plan_from_order
  · exact filtered_pairwise p _
  · intro j hj e
    have h := (mem_out S j).mp hj |>.1
    exact input_noread (by omega) e h
  · intro j hj e
    have hj := (mem_out S j).mp hj |>.1
    rcases input_cases p j e with hb | ⟨i, hi, he⟩
    · exact Or.inl (by simp [allAvailable, hb])
    by_cases hm : BitVec.ofNat 4 (dest i) ∈ S
    · have hi' := (mem_in S i).mpr ⟨by omega, hm⟩
      exact Or.inl (by simp [allAvailable, he]; exact Or.inl ⟨i, hi', rfl⟩)
    · exact Or.inr ⟨i, (mem_out S i).mpr ⟨by omega, hm⟩, he⟩


def signal (p : List Gate4) (k : Nat) : BitVec 64 := packedResult p (BitVec.ofNat 4 k)

def initial (k : Nat) : BitVec 64 :=
  TwoOutputNormalization.read 0 (BitVec.allOnes 64) packedInputs (BitVec.ofNat 4 k)

private theorem nat_of_code (k : Nat) (hk : k < 16) : (BitVec.ofNat 4 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 16)]

private theorem source_bound (j k : Nat) (hk : k < 16) : effective j k < 16 := by
  unfold effective
  split <;> omega

private theorem effective_bit (p : List Gate4) (j r k : Nat) (hj : j ≤ 8) (hk : k < 16) :
    wireBit p j r k = wireBit p 8 r (effective j k) := by
  by_cases he : k < dest j ∨ 14 ≤ k
  · by_cases h14 : k = 14
    · simp [wireBit, known, effective, h14]
    by_cases h15 : k = 15
    · simp [wireBit, known, effective, h15]
    by_cases hin : k < 6
    · simp [wireBit, known, effective, he, h14, h15, hin]
    have havail : k < 6 + j := by unfold dest at he; omega
    have hfull : k < 6 + 8 := by omega
    simp [wireBit, known, effective, he, h14, h15, hin, havail, hfull]
  · have h14 : k ≠ 14 := by omega
    have h15 : k ≠ 15 := by omega
    have hin : ¬ k < 6 := by unfold dest at he; omega
    have havail : ¬ k < 6 + j := by simpa [dest] using (not_or.mp he).1
    simp [wireBit, known, effective, he, h14, h15, hin, havail]

private theorem signal_bit (p : List Gate4) (hp : p.length = 8) (r k : Nat)
    (hr : r < 64) (hk : k < 16) : (signal p k).getLsbD r = wireBit p 8 r k := by
  have h := outputBit p hp (BitVec.ofNat 4 k) r hr
  rw [nat_of_code k hk] at h
  exact h.symm

private theorem from_input_bit (p : List Gate4) (hp : p.length = 8) (j r : Nat)
    (hj : j < 8) (hr : r < 64) (e : Bool) :
    (signal p (input p j e)).getLsbD r = wireBit p j r (arg e (pick p j)).toNat := by
  have hk : (arg e (pick p j)).toNat < 16 := by simpa using (arg e (pick p j)).isLt
  unfold input
  rw [signal_bit p hp _ _ hr (source_bound j _ hk)]
  exact (effective_bit p j r _ (by omega) hk).symm

theorem step_signal (p : List Gate4) (hp : p.length = 8) (j : Nat) (hj : j < 8) :
    signal p (dest j) = packedOp (pick p j).1 (signal p (input p j false)) (signal p (input p j true)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  change gateBit p j r = _
  rw [gateBit_eval p hp j r hj hr]
  have h₀ := from_input_bit p hp j r hj hr false
  have h₁ := from_input_bit p hp j r hj hr true
  cases hd : (pick p j).1 <;> simp [packedOp, boolOp, h₀, h₁]

theorem initial_signal (p : List Gate4) (hp : p.length = 8) (k : Nat) (hk : k ∈ base) :
    signal p k = initial k := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  have hbase := (mem_base_iff k).mp hk
  have hk16 : k < 16 := by omega
  have hke : k < dest 0 ∨ 14 ≤ k := by unfold dest; omega
  have he : effective 0 k = k := by simp [effective, hke]
  rw [signal_bit p hp _ _ hr hk16]
  have h := effective_bit p 0 r k (by omega) hk16
  rw [he] at h
  rw [← h, wireBit_read p hp 0 r k (by omega) hr hk16]
  rfl


inductive Run : Nat → List (BitVec 64) → List (BitVec 64) → Prop
  | nil (bank) : Run 0 bank bank
  | cons {n : Nat} {bank result : List (BitVec 64)} {a b : BitVec 64}
      (o : Bool) (ha : a ∈ bank) (hb : b ∈ bank)
      (tail : Run n (packedOp o a b :: bank) result) : Run (n + 1) bank result

private theorem all_cons (start rest : List Nat) (j : Nat) :
    allAvailable start (j :: rest) = allAvailable (dest j :: start) rest := by
  simp [allAvailable, List.reverse_cons, List.append_assoc]

theorem replay_plan (p : List Gate4) (hp : p.length = 8) {start order : List Nat}
    (plan : Plan p start order) (bounded : ∀ j ∈ order, j < 8) :
    Run order.length (start.map (signal p)) ((allAvailable start order).map (signal p)) := by
  induction plan with
  | nil start => exact Run.nil _
  | @cons start j rest hInputs tail ih =>
      have hj := bounded j (by simp)
      have ht := ih (fun k hk => bounded k (by simp [hk]))
      rw [all_cons, List.length_cons]
      refine Run.cons (pick p j).1 (List.mem_map.mpr ⟨_, hInputs false, rfl⟩)
        (List.mem_map.mpr ⟨_, hInputs true, rfl⟩) ?_
      simpa only [List.map_cons, step_signal p hp j hj] using ht

theorem initial_bank (p : List Gate4) (hp : p.length = 8) (start : List Nat)
    (h : ∀ k ∈ start, k ∈ base) : start.map (signal p) = start.map initial := by
  apply List.map_congr_left
  exact fun k hk => initial_signal p hp k (h k hk)

private theorem mem_available (bank order : List Nat) (k : Nat) :
    k ∈ allAvailable bank order ↔ k ∈ bank ∨ ∃ j ∈ order, dest j = k := by
  simp [allAvailable, or_comm]

private theorem wire_id_cases (k : Nat) (h : k < 16) : k ∈ base ∨ ∃ j < 8, dest j = k := by
  by_cases hb : k ∈ base
  · exact Or.inl hb
  · rw [mem_base_iff] at hb
    exact Or.inr ⟨k-6, by omega, by unfold dest; omega⟩

theorem cone_output_available (p : List Gate4) (o : BitVec 4) (avoid : Fin 6)
    (S : Set (BitVec 4)) [DecidablePred (· ∈ S)] (hs : PackedCone p o (BitVec.ofNat 4 avoid.val) S) :
    o.toNat ∈ allAvailable (cleanBase avoid) (inside S) := by
  apply (mem_available _ _ _).mpr
  rcases wire_id_cases o.toNat (by simpa using o.isLt) with hb | ⟨j, hj, hdest⟩
  · apply Or.inl
    have hne : o.toNat ≠ avoid.val := by
      intro he
      apply hs.2.1
      rw [← he, BitVec.ofNat_toNat]
      simpa using hs.1
    simp [cleanBase, hb, hne]
  · apply Or.inr
    have hm : BitVec.ofNat 4 (dest j) ∈ S := by
      rw [hdest, BitVec.ofNat_toNat]
      simpa using hs.1
    exact ⟨j, (mem_in S j).mpr ⟨hj, hm⟩, hdest⟩

theorem output_available (o : BitVec 4) (S : Set (BitVec 4)) [DecidablePred (· ∈ S)] :
    o.toNat ∈ allAvailable (allAvailable base (inside S)) (outside S) := by
  apply (mem_available _ _ _).mpr
  rcases wire_id_cases o.toNat (by simpa using o.isLt) with hb | ⟨j, hj, hdest⟩
  · exact Or.inl ((mem_available _ _ _).mpr (Or.inl hb))
  by_cases hm : BitVec.ofNat 4 (dest j) ∈ S
  · exact Or.inl ((mem_available _ _ _).mpr (Or.inr ⟨j, (mem_in S j).mpr ⟨hj, hm⟩, hdest⟩))
  · exact Or.inr ⟨j, (mem_out S j).mpr ⟨hj, hm⟩, hdest⟩

theorem Plan.weaken {p : List Gate4} {start order : List Nat} (h : Plan p start order)
    {larger : List Nat} (sub : start ⊆ larger) : Plan p larger order := by
  induction h generalizing larger with
  | nil _ => exact Plan.nil _
  | @cons start j order hIn tail ih =>
      apply Plan.cons (fun e => sub (hIn e))
      apply ih
      intro k hk
      rcases List.mem_cons.mp hk with he | hm
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons.mpr (Or.inr (sub hm))

private theorem mem_extended_bank (S : Set (BitVec 4)) [DecidablePred (· ∈ S)] (avoid : Fin 6) :
    allAvailable base (inside S) ⊆ allAvailable (cleanBase avoid) (inside S) ++ [avoid.val] := by
  intro k hk
  rcases (mem_available _ _ _).mp hk with hb | hg
  · by_cases h : k = avoid.val
    · simp [h]
    · have hm : k ∈ cleanBase avoid := by simp [cleanBase, hb, h]
      exact List.mem_append_left _ ((mem_available _ _ _).mpr (Or.inl hm))
  · exact List.mem_append_left _ ((mem_available _ _ _).mpr (Or.inr hg))

theorem split_runs (p : List Gate4) (hp : p.length = 8) (a b : BitVec 4) (avoid : Fin 6)
    (h : ∃ S, PackedCone p b (BitVec.ofNat 4 avoid.val) S) :
    ∃ n m : Nat, ∃ core final : List (BitVec 64),
      n + m = 8 ∧ Run n ((cleanBase avoid).map initial) core ∧ packedResult p b ∈ core ∧
      Run m (core ++ [initial avoid.val]) final ∧ packedResult p a ∈ final := by
  classical
  obtain ⟨S, hS⟩ := h
  let coreIds := allAvailable (cleanBase avoid) (inside S)
  let finalIds := allAvailable (coreIds ++ [avoid.val]) (outside S)
  have start_plan := inside_plan p hp b avoid S hS
  have end_plan := (outside_plan p S).weaken (mem_extended_bank S avoid)
  have hin (j : Nat) (hj : j ∈ inside S) : j < 8 := (mem_in S j).mp hj |>.1
  have hout (j : Nat) (hj : j ∈ outside S) : j < 8 := (mem_out S j).mp hj |>.1
  have start_run := replay_plan p hp start_plan hin
  have end_run := replay_plan p hp end_plan hout
  have clean_sub : cleanBase avoid ⊆ base := fun _ hk => List.mem_of_mem_filter hk
  rw [initial_bank p hp _ (fun k hk => clean_sub hk)] at start_run
  have ha : avoid.val ∈ base := (mem_base_iff _).mpr (Or.inl avoid.isLt)
  have hcore : packedResult p b ∈ coreIds.map (signal p) := by
    have hm : signal p b.toNat ∈ coreIds.map (signal p) :=
      List.mem_map.mpr ⟨b.toNat, cone_output_available p b avoid S hS, rfl⟩
    simpa [signal] using hm
  have hfinal : packedResult p a ∈ finalIds.map (signal p) := by
    have hm : a.toNat ∈ finalIds := by
      apply (mem_available _ _ _).mpr
      rcases (mem_available _ _ _).mp (output_available a S) with hl | hr
      · exact Or.inl (mem_extended_bank S avoid hl)
      · exact Or.inr hr
    have hin' : signal p a.toNat ∈ finalIds.map (signal p) := List.mem_map.mpr ⟨a.toNat, hm, rfl⟩
    simpa [signal] using hin'
  refine ⟨(inside S).length, (outside S).length, coreIds.map (signal p), finalIds.map (signal p),
    budget_length S, start_run, hcore, ?_, hfinal⟩
  simpa only [List.map_append, List.map_singleton, initial_signal p hp avoid.val ha] using end_run

theorem original_split_runs (C : PEqualNP.CircuitLowerBounds.Circuit)
    (h : PEqualNP.MetaComplexity.Monotone2 C) (hc : C.size ≤ 8)
    (z : Nat) (avoid : Fin 6) (S : Set Nat) (hs : NativeCone C z avoid.val S)
    (T U : BitVec 64)
    (ha : ∀ row : Fin 64, C.eval (rowInput row) = bit row T)
    (hb : ∀ row : Fin 64, (C.wires (rowInput row)).getD z false = bit row U) :
    ∃ n m : Nat, ∃ core final : List (BitVec 64),
      n + m = 8 ∧ Run n ((cleanBase avoid).map initial) core ∧ U ∈ core ∧
      Run m (core ++ [initial avoid.val]) final ∧ T ∈ final := by
  obtain ⟨n, m, core, final, hbnd, hcore, hu, hfinal, ht⟩ :=
    split_runs (padded C) (padded_length C hc) (outputIndex C C.output) (outputIndex C z) avoid
      ⟨packedConeSet C S, preserve_cone C hc z avoid.val avoid.isLt S hs⟩
  rw [packed_matches C h hc C.output T ha] at ht
  rw [packed_matches C h hc z U hb] at hu
  exact ⟨n, m, core, final, hbnd, hcore, hu, hfinal, ht⟩

end TwoOutputSplit

namespace TwoOutputMinimalCone
open TwoOutputNormalization TwoOutputCNF

def sourceId (p : List Gate4) (j : Nat) (e : Bool) : Nat :=
  (arg e (pick p j)).toNat


def ReadsEarlier (p : List Gate4) : Prop :=
  ∀ j < 8, ∀ e : Bool, sourceId p j e < 6 + j ∨ 14 ≤ sourceId p j e


inductive Ancestor (p : List Gate4) (o : Nat) : Nat → Prop
  | output : Ancestor p o o
  | source {j : Nat} (hj : j < 8) (parent : Ancestor p o (6 + j)) (e : Bool) :
      Ancestor p o (sourceId p j e)

def minimal (p : List Gate4) (o : BitVec 4) : Set (BitVec 4) :=
  {v | Ancestor p o.toNat v.toNat}

private theorem nat_index (i : Nat) (hi : i < 16) : (BitVec.ofNat 4 i).toNat = i := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 16)]

private theorem pick_get (p : List Gate4) (j : Nat) (h : j < p.length) :
    p[j]? = some (pick p j) := by
  simp only [pick, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem contains_source (p : List Gate4) (hp : p.length = 8) (o a : BitVec 4)
    (S : Set (BitVec 4)) (hs : PackedCone p o a S) (j : Nat) (hj : j < 8)
    (hm : BitVec.ofNat 4 (6 + j) ∈ S) (e : Bool) : BitVec.ofNat 4 (sourceId p j e) ∈ S := by
  obtain ⟨hl, hr⟩ := hs.2.2 ⟨j, hj⟩ (pick p j) (pick_get p j (by omega)) hm
  cases e
  · simpa [sourceId, arg] using hl
  · simpa [sourceId, arg] using hr

theorem contained (p : List Gate4) (hp : p.length = 8) (o a : BitVec 4)
    (S : Set (BitVec 4)) (hs : PackedCone p o a S) : minimal p o ⊆ S := by
  have h (k : Nat) (hk : Ancestor p o.toNat k) : BitVec.ofNat 4 k ∈ S := by
    induction hk with
    | output => simpa using hs.1
    | @source j hj _ e ih => exact contains_source p hp o a S hs j hj ih e
  intro k hk
  simpa using h k.toNat hk

theorem minimal_is_cone (p : List Gate4) (hp : p.length = 8) (o a : BitVec 4)
    (S : Set (BitVec 4)) (hs : PackedCone p o a S) : PackedCone p o a (minimal p o) := by
  refine ⟨Ancestor.output, fun h => hs.2.1 (contained p hp o a S hs h), ?_⟩
  intro j g hg hm
  have he := pick_get p j.val (by have := j.isLt; omega)
  have hq : g = pick p j.val := Option.some.inj (hg.symm.trans he)
  subst g
  have hAncestor : Ancestor p o.toNat (6 + j.val) := by
    have hj := j.isLt
    change Ancestor p o.toNat (BitVec.ofNat 4 (6 + j.val)).toNat at hm
    rwa [nat_index _ (by omega)] at hm
  exact ⟨Ancestor.source j.isLt hAncestor false, Ancestor.source j.isLt hAncestor true⟩

theorem later_consumer (p : List Gate4) (o : BitVec 4) (hEarly : ReadsEarlier p)
    (i : Nat) (hi : i < 8) (hm : BitVec.ofNat 4 (6 + i) ∈ minimal p o) (hne : 6 + i ≠ o.toNat) :
    ∃ j < 8, i < j ∧ BitVec.ofNat 4 (6 + j) ∈ minimal p o ∧
      ∃ e : Bool, sourceId p j e = 6 + i := by
  change Ancestor p o.toNat (BitVec.ofNat 4 (6 + i)).toNat at hm
  rw [nat_index _ (by omega)] at hm
  generalize hwire : 6 + i = w at hm
  cases hm with
  | output => exact (hne hwire).elim
  | @source j hj hp e =>
      have hread := hEarly j hj e
      have hlt : i < j := by omega
      have hmem : BitVec.ofNat 4 (6 + j) ∈ minimal p o := by
        change Ancestor p o.toNat (BitVec.ofNat 4 (6+j)).toNat
        rwa [nat_index _ (by omega)]
      exact ⟨j, hj, hlt, hmem, e, rfl⟩

private theorem wire_before (w i : Nat) (hw : w ≤ 14) :
    (wireIndex w i).toNat < w ∨ 14 ≤ (wireIndex w i).toNat := by
  unfold wireIndex
  split
  · rename_i hi
    rw [nat_index _ (by omega)]
    exact Or.inl hi
  · exact Or.inr (by decide)

private theorem encoded_before (w : Nat) (g : PEqualNP.CircuitLowerBounds.Gate) (hw : w ≤ 14)
    (e : Bool) : (arg e (encodeGate w g)).toNat < w ∨ 14 ≤ (arg e (encodeGate w g)).toNat := by
  cases h : g.inputs with
  | nil =>
      cases d : isOr g.op <;> cases e <;> apply Or.inr <;> simp [encodeGate, h, d, arg]
  | cons a rest =>
      cases rest with
      | nil => cases e <;> simpa only [encodeGate, h, arg, Bool.false_eq_true, ite_false, ite_true] using wire_before w a hw
      | cons b rest =>
          cases e
          · simpa only [encodeGate, h, arg, Bool.false_eq_true, ite_false] using wire_before w a hw
          · simpa only [encodeGate, h, arg, ite_true] using wire_before w b hw

private theorem enc_length (w : Nat) (gs : List PEqualNP.CircuitLowerBounds.Gate) :
    (encodeList w gs).length = gs.length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => simp [encodeList, ih]

private theorem enc_at (w : Nat) (gs : List PEqualNP.CircuitLowerBounds.Gate) (j : Nat) :
    (encodeList w gs)[j]? = (gs[j]?).map (encodeGate (w + j)) := by
  induction gs generalizing w j with
  | nil => simp [encodeList]
  | cons g gs ih => cases j <;> simp [encodeList, ih, Nat.add_comm, Nat.add_left_comm]

theorem padded_reads_earlier (C : PEqualNP.CircuitLowerBounds.Circuit) (hc : C.size ≤ 8) :
    ReadsEarlier (padded C) := by
  intro j hj e
  change (arg e (pick (padded C) j)).toNat < 6+j ∨ 14 ≤ (arg e (pick (padded C) j)).toNat
  by_cases h : j < C.gates.length
  · have hi : j < (encodeList 6 C.gates).length := by simpa only [enc_length] using h
    have hslot : (padded C)[j]? = some (encodeGate (6+j) C.gates[j]) := by
      simp only [padded, List.getElem?_append_left hi, enc_at, List.getElem?_eq_getElem h, Option.map_some]
    rw [pick, List.getD_eq_getElem?_getD, hslot, Option.getD_some]
    exact encoded_before _ _ (by omega) e
  · have hi : (encodeList 6 C.gates).length ≤ j := by rw [enc_length]; omega
    have hjpad : j - (encodeList 6 C.gates).length < 8 - C.size := by
      rw [enc_length]
      change C.gates.length ≤ 8 at hc
      change j - C.gates.length < 8 - C.gates.length
      omega
    have hslot : (padded C)[j]? = some (false, 14, 14) := by
      simp [padded, List.getElem?_append_right hi, hjpad]
    rw [pick, List.getD_eq_getElem?_getD, hslot, Option.getD_some]
    cases e <;> exact Or.inr (by decide)

end TwoOutputMinimalCone

namespace CofactorInputs
open TwoOutputNormalization TwoOutputSplit

def low : Fin 6 → Nat := ![18, 17, 0, 35, 3, 11]
def high : Fin 6 → Nat := ![19, 19, 0, 43, 19, 43]
def stable (i : Fin 6) (value : BitVec 64) : Prop :=
  value.getLsbD (low i) = value.getLsbD (high i)
abbrev output : BitVec 64 := 9838262921862840320

private instance (i : Fin 6) (v : BitVec 64) : Decidable (stable i v) := inferInstanceAs
  (Decidable (v.getLsbD (low i) = v.getLsbD (high i)))

private theorem essential : ∀ i : Fin 6, i.val ≠ 2 → ¬ stable i output := by decide +kernel
private theorem stable_initial : ∀ (i : Fin 6) (k : Fin 16), i.val ≠ k.val →
    stable i (initial k.val) := by decide +kernel
private theorem not_initial : ∀ k : Fin 16, k.val ∈ base → initial k.val ≠ output := by decide +kernel
private theorem base_bound (k : Nat) (h : k ∈ base) : k < 16 := by
  simp [base] at h
  omega

private theorem stable_operation (i : Fin 6) {a b : BitVec 64} (o : Bool)
    (ha : stable i a) (hb : stable i b) : stable i (packedOp o a b) := by
  unfold stable at ha hb ⊢
  cases o <;> simp [packedOp, ha, hb]

private theorem run_stable (i : Fin 6) {n b f} (h : TwoOutputSplit.Run n b f)
    (hb : ∀ v ∈ b, stable i v) : ∀ v ∈ f, stable i v := by
  induction h with
  | nil b => exact hb
  | @cons n b f a c op ha hc tail ih =>
      apply ih
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact stable_operation i op (hb a ha) (hb c hc)
      · exact hb v hv

private theorem remove_input (p : List Gate4) {b order : List Nat} (i : Nat) (hib : i < 6)
    (h : Plan p b order) (notUsed : ∀ j ∈ order, ∀ side, input p j side ≠ i) :
    Plan p (b.erase i) order := by
  induction h with
  | nil b => exact Plan.nil _
  | @cons b j rest hsrc tail ih =>
      have unused : ∀ j ∈ rest, ∀ side, input p j side ≠ i := fun k hk =>
        notUsed k (List.mem_cons_of_mem _ hk)
      have hdest : dest j ≠ i := by unfold dest; omega
      have tail' := ih unused
      rw [List.erase_cons_tail (by simpa using hdest)] at tail'
      exact Plan.cons (fun e =>
        (List.mem_erase_of_ne (notUsed j List.mem_cons_self e)).mpr (hsrc e)) tail'

theorem each_input_is_read (p : List Gate4) (hp : p.length = 8) (i : Fin 6) (h2 : i.val ≠ 2)
    (order : List Nat) (bounds : ∀ j ∈ order, j < 8) (h : Plan p (cleanBase 2) order)
    (o : Nat) (ho : o ∈ allAvailable (cleanBase 2) order)
    (hv : signal p o = output) :
    ∃ j ∈ order, ∃ e : Bool, input p j e = i.val := by
  by_contra hn
  have unused : ∀ j ∈ order, ∀ e : Bool, input p j e ≠ i.val :=
    fun j hj e eq => hn ⟨j,hj,e,eq⟩
  have removed := remove_input p i.val i.isLt h unused
  have hrun := replay_plan p hp removed bounds
  have state : ∀ v ∈ ((cleanBase 2).erase i.val).map (signal p), stable i v := by
    intro v hin
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hin
    have baseMem : k ∈ base := by
      have hbase : k ∈ cleanBase 2 := List.mem_of_mem_erase hk
      exact (List.mem_filter.mp hbase).1
    have hnd : (cleanBase 2).Nodup := by decide +kernel
    have hki : i.val ≠ k := fun eq => hnd.not_mem_erase (eq ▸ hk)
    rw [initial_signal p hp k baseMem]
    exact stable_initial i ⟨k,base_bound k baseMem⟩ hki
  have oNe : o ≠ i.val := by
    intro he
    have ib : i.val ∈ base := by simp [base, i.isLt]
    have heq : initial i.val = output := by
      simpa only [he, initial_signal p hp i.val ib] using hv
    exact not_initial ⟨i.val, by omega⟩ ib heq
  have hout : o ∈ allAvailable ((cleanBase 2).erase i.val) order := by
    unfold allAvailable at ho ⊢
    rcases List.mem_append.mp ho with he | he
    · exact List.mem_append_left _ he
    · exact List.mem_append_right _ ((List.mem_erase_of_ne oNe).mpr he)
  have stableOut := run_stable i hrun state _ (List.mem_map.mpr ⟨o,hout,rfl⟩)
  rw [hv] at stableOut
  exact essential i h2 stableOut

end CofactorInputs

namespace TwoOutputConeCount
open TwoOutputNormalization TwoOutputSplit TwoOutputMinimalCone

def operands (p : List Gate4) (order : List Nat) : List Nat :=
  order.flatMap fun j => [input p j false, input p j true]

private theorem operands_length (p : List Gate4) (order : List Nat) :
    (operands p order).length = 2 * order.length := by
  induction order with
  | nil => rfl
  | cons j rest ih =>
      simp only [operands, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
      omega

private theorem read_mem_operands (p : List Gate4) (order : List Nat) {j : Nat}
    (h : j ∈ order) (e : Bool) : input p j e ∈ operands p order := by
  apply List.mem_flatMap.mpr
  refine ⟨j, h, ?_⟩
  cases e <;> simp

def rawRequired : Finset Nat := (Finset.range 6).erase 2

def gateRequired (order : List Nat) (o : Nat) : Finset Nat :=
  (order.toFinset.image dest).erase o



theorem count_from_reads (p : List Gate4) (order : List Nat) (o : Nat) (hn : order.Nodup)
    (raw : ∀ i : Fin 6, i.val ≠ 2 → ∃ j ∈ order, ∃ e : Bool, input p j e = i.val)
    (used : ∀ i ∈ order, dest i ≠ o → ∃ j ∈ order, ∃ e : Bool, input p j e = dest i) :
    4 ≤ order.length := by
  have raw_card : rawRequired.card = 5 := by decide +kernel
  have gate_card : (order.toFinset.image dest).card = order.length := by
    rw [Finset.card_image_of_injective]
    · exact List.toFinset_card_of_nodup hn
    · intro a b h
      unfold dest at h
      omega
  have gate_lower : order.length ≤ (gateRequired order o).card + 1 := by
    unfold gateRequired
    rw [Finset.card_erase_eq_ite, gate_card]
    split <;> omega
  have disjoint : Disjoint rawRequired (gateRequired order o) := by
    apply Finset.disjoint_left.mpr
    intro k hk hg
    have hraw : k < 6 := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hg).2
    unfold dest at hj
    omega
  have reads : rawRequired ∪ gateRequired order o ⊆ (operands p order).toFinset := by
    intro k hk
    apply List.mem_toFinset.mpr
    rcases Finset.mem_union.mp hk with hr | hg
    · obtain ⟨hn, hi⟩ := Finset.mem_erase.mp hr
      obtain ⟨j, hj, e, he⟩ := raw ⟨k, Finset.mem_range.mp hi⟩ hn
      change input p j e = k at he
      rw [← he]
      exact read_mem_operands p order hj e
    · obtain ⟨hne, hgate⟩ := Finset.mem_erase.mp hg
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hgate
      obtain ⟨j, hj, e, he⟩ := used i (List.mem_toFinset.mp hi) hne
      rw [← he]
      exact read_mem_operands p order hj e
  have hcount := (Finset.card_le_card reads).trans (List.toFinset_card_le _)
  rw [Finset.card_union_eq_card_add_card.mpr disjoint, raw_card, operands_length] at hcount
  omega

private theorem inside_iff (S : Set (BitVec 4)) [DecidablePred (· ∈ S)] (j : Nat) :
    j ∈ inside S ↔ j < 8 ∧ BitVec.ofNat 4 (dest j) ∈ S := by
  simp [inside, marked, labels]

private theorem inside_nodup (S : Set (BitVec 4)) [DecidablePred (· ∈ S)] : (inside S).Nodup :=
  List.Nodup.filter (marked S) List.nodup_range

private theorem effective_of_earlier (p : List Gate4) (h : ReadsEarlier p) (j : Nat)
    (hj : j < 8) (e : Bool) : input p j e = sourceId p j e := by
  have hprior : sourceId p j e < dest j ∨ 14 ≤ sourceId p j e := h j hj e
  change effective j (sourceId p j e) = sourceId p j e
  simp only [effective, hprior, ite_true]

private theorem output_not_initial : ∀ k : Fin 16, k.val ∈ base →
    initial k.val ≠ CofactorInputs.output := by decide +kernel

theorem output_is_gate (p : List Gate4) (hp : p.length = 8) (o : BitVec 4)
    [DecidablePred (· ∈ minimal p o)] (S : Set (BitVec 4))
    (hs : PackedCone p o (BitVec.ofNat 4 (2 : Fin 6).val) S)
    (hv : packedResult p o = CofactorInputs.output) :
    ∃ j ∈ inside (minimal p o), dest j = o.toNat := by
  have hmin := minimal_is_cone p hp o _ S hs
  have hav := cone_output_available p o 2 (minimal p o) hmin
  have hv' : signal p o.toNat = CofactorInputs.output := by simpa [signal] using hv
  unfold allAvailable at hav
  rcases List.mem_append.mp hav with hin | hin
  · obtain ⟨j, hj, he⟩ := List.mem_map.mp hin
    exact ⟨j, List.mem_reverse.mp hj, he⟩
  · have hbase := List.mem_of_mem_filter hin
    have hb : o.toNat < 16 := by simpa using o.isLt
    rw [initial_signal p hp o.toNat hbase] at hv'
    exact (output_not_initial ⟨o.toNat, hb⟩ hbase hv').elim

theorem cofactor_cone_count (p : List Gate4) (hp : p.length = 8) (o : BitVec 4)
    [DecidablePred (· ∈ minimal p o)] (hEarly : ReadsEarlier p) (S : Set (BitVec 4))
    (hs : PackedCone p o (BitVec.ofNat 4 (2 : Fin 6).val) S)
    (hv : packedResult p o = CofactorInputs.output) : 4 ≤ (inside (minimal p o)).length := by
  let T := minimal p o
  let order := inside T
  have hmin := minimal_is_cone p hp o _ S hs
  have hplan : Plan p (cleanBase 2) order := inside_plan p hp o 2 T hmin
  have hbounds (j : Nat) (hj : j ∈ order) : j < 8 := (inside_iff T j).mp hj |>.1
  have hav := cone_output_available p o 2 T hmin
  have hv' : signal p o.toNat = CofactorInputs.output := by simpa [signal] using hv
  apply count_from_reads p order o.toNat (inside_nodup T)
  · intro i hi
    exact CofactorInputs.each_input_is_read p hp i hi order hbounds hplan o.toNat hav hv'
  · intro i hi hne
    have hi' := (inside_iff T i).mp hi
    obtain ⟨j, hj, _, hm, e, he⟩ := later_consumer p o hEarly i hi'.1 hi'.2 hne
    refine ⟨j, (inside_iff T j).mpr ⟨hj, hm⟩, e, ?_⟩
    exact (effective_of_earlier p hEarly j hj e).trans he

theorem original_cofactor_cone_count (C : PEqualNP.CircuitLowerBounds.Circuit)
    (h : PEqualNP.MetaComplexity.Monotone2 C) (hc : C.size ≤ 8) (z : Nat) (S : Set Nat)
    [DecidablePred (· ∈ minimal (padded C) (outputIndex C z))]
    (hs : NativeCone C z (2 : Fin 6).val S)
    (hv : ∀ row : Fin 64, (C.wires (rowInput row)).getD z false = bit row CofactorInputs.output) :
    4 ≤ (inside (minimal (padded C) (outputIndex C z))).length :=
  cofactor_cone_count (padded C) (padded_length C hc) (outputIndex C z)
    (padded_reads_earlier C hc) (packedConeSet C S)
    (preserve_cone C hc z (2 : Fin 6).val (2 : Fin 6).isLt S hs)
    (packed_matches C h hc z CofactorInputs.output hv)

end TwoOutputConeCount

namespace SignalProjection

def sample {w : Nat} (rows : List Nat) (x : BitVec w) : BitVec rows.length :=
  (BitVec.ofBoolListLE (rows.map x.getLsbD)).cast (by simp)

theorem sample_bit {w : Nat} (rows : List Nat) (x : BitVec w) (i : Nat) (hi : i < rows.length) :
    (sample rows x).getLsbD i = x.getLsbD rows[i] := by
  rw [sample, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]

theorem sample_and {w : Nat} (rows : List Nat) (a b : BitVec w) :
    sample rows (a &&& b) = sample rows a &&& sample rows b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [sample_bit rows _ i hi]

theorem sample_or {w : Nat} (rows : List Nat) (a b : BitVec w) :
    sample rows (a ||| b) = sample rows a ||| sample rows b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [sample_bit rows _ i hi]

theorem sample_zero (w : Nat) (rows : List Nat) : sample rows (0 : BitVec w) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [sample_bit rows _ i hi]

theorem sample_ones {w : Nat} (rows : List Nat) (h : ∀ r ∈ rows, r < w) :
    sample rows (BitVec.allOnes w) = BitVec.allOnes rows.length := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hr := h rows[i] (List.getElem_mem hi)
  simp [sample_bit rows _ i hi, hr, hi]

def forestRows : List Nat := [7,11,13,19,35,39,43,53,62]
def jointRows : List Nat := [3,7,15,19,23,25,27,29,30]

theorem forestCofactor : sample forestRows (9838262921862840320 : BitVec 64) = 72 := by decide +kernel

theorem jointTables : sample jointRows (2290124800 : BitVec 32) = 84 ∧
    sample jointRows (2829625504 : BitVec 32) = 222 ∧
    sample jointRows (2829623456 : BitVec 32) = 222 := by decide +kernel

end SignalProjection

namespace TwoOutputStructural

abbrev Sig := BitVec 32
abbrev Row := Fin 32

def G : Sig := 2290124800
def H : Sig := 2829625504
def U : Sig := 2829623456
def raw : List Sig := [2863311530,3435973836,4042322160,4278255360,4294901760]

def bit (t : Sig) (r : Row) : Bool := t.getLsbD r.val

def inputLE (r s : Row) : Prop := r.val &&& s.val = r.val
instance (r s : Row) : Decidable (inputLE r s) := inferInstanceAs (Decidable (_ = _))

def monotone (t : Sig) : Prop := ∀ r s : Row, inputLE r s → bit t r = true → bit t s = true

def smaller (t u : Sig) : Prop := ∀ r : Row, bit t r = true → bit u r = true

private theorem uGenerators : ∀ r : Row, bit U r = true → inputLE 5 r ∨ inputLE 19 r := by
  decide +kernel

private theorem gAtGenerator : bit G 5 = false ∧ bit G 19 = false := by decide
private theorem hAtGenerator : bit H 5 = true ∧ bit H 19 = true := by decide

private theorem hExtra : ∀ r : Row, bit H r = true → bit U r = true ∨ r = 11 := by
  decide +kernel

theorem completion (v : Sig) (mv : monotone v) (upper : smaller v H)
    (lower : ∀ r : Row, bit H r = true → bit G r = false → bit v r = true) :
    v = U ∨ v = H := by
  have on5 := lower 5 hAtGenerator.1 gAtGenerator.1
  have on19 := lower 19 hAtGenerator.2 gAtGenerator.2
  have uv : smaller U v := by
    intro r hr
    rcases uGenerators r hr with ha | hb
    · exact mv 5 r ha on5
    · exact mv 19 r hb on19
  have ext {t u : Sig} (a : smaller t u) (b : smaller u t) : t = u := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    apply Bool.eq_iff_iff.mpr
    exact ⟨a ⟨i,hi⟩,b ⟨i,hi⟩⟩
  by_cases exc : bit v 11 = true
  · right
    apply ext upper
    intro r hr
    rcases hExtra r hr with h | rfl
    · exact uv r h
    · exact exc
  · left
    apply ext _ uv
    intro r hr
    rcases hExtra r (upper r hr) with h | rfl
    · exact h
    · exact (exc hr).elim

abbrev Pair := Sig × Sig
def independent (a : Sig) : Pair := (a,a)
def varying : Pair := (0, BitVec.allOnes 32)
def targets : Pair := (G,H)
def combine (isOr : Bool) (x y : Pair) : Pair :=
  if isOr then (x.1 ||| y.1, x.2 ||| y.2) else (x.1 &&& y.1, x.2 &&& y.2)

private theorem G_ne_zero : G ≠ 0 := by decide
private theorem H_ne_full : H ≠ BitVec.allOnes 32 := by decide
private theorem stepAnd (a : Sig) : combine false varying (independent a) = (0,a) := by
  change (0#32 &&& a, BitVec.allOnes 32 &&& a) = (0#32,a)
  rw [BitVec.zero_and, BitVec.allOnes_and]
private theorem stepOr (a : Sig) :
    combine true varying (independent a) = (a,BitVec.allOnes 32) := by
  change (0#32 ||| a, BitVec.allOnes 32 ||| a) = (a,BitVec.allOnes 32)
  rw [BitVec.zero_or, BitVec.allOnes_or]

theorem oneExternal (o : Bool) (a : Sig) : combine o varying (independent a) ≠ targets := by
  intro e
  cases o
  · apply G_ne_zero
    rw [stepAnd] at e
    exact (congrArg Prod.fst e).symm
  · apply H_ne_full
    rw [stepOr] at e
    exact (congrArg Prod.snd e).symm

theorem twoExternal (o p : Bool) (a b : Sig)
    (same : combine p (combine o varying (independent a)) (independent b) = targets) :
    b = H ∨ (b = G ∧ a ||| G = H) := by
  cases o <;> cases p
  · rw [stepAnd] at same
    have l : 0#32 &&& b = G := congrArg Prod.fst same
    rw [BitVec.zero_and] at l
    exact (G_ne_zero l.symm).elim
  · rw [stepAnd] at same
    have l : 0#32 ||| b = G := congrArg Prod.fst same
    have r : a ||| b = H := congrArg Prod.snd same
    rw [BitVec.zero_or] at l
    exact Or.inr ⟨l,l ▸ r⟩
  · rw [stepOr] at same
    have r : BitVec.allOnes 32 &&& b = H := congrArg Prod.snd same
    rw [BitVec.allOnes_and] at r
    exact Or.inl r
  · rw [stepOr] at same
    have r : BitVec.allOnes 32 ||| b = H := congrArg Prod.snd same
    rw [BitVec.allOnes_or] at r
    exact (H_ne_full r.symm).elim

theorem twoExternalRepeated (o p : Bool) (a : Sig) :
    combine p (combine o varying (independent a)) varying ≠ targets := by
  intro same
  cases p
  · apply G_ne_zero
    have l : (combine o varying (independent a)).1 &&& 0#32 = G := congrArg Prod.fst same
    rw [BitVec.and_zero] at l
    exact l.symm
  · apply H_ne_full
    have r : (combine o varying (independent a)).2 ||| BitVec.allOnes 32 = H :=
      congrArg Prod.snd same
    rw [BitVec.or_comm, BitVec.allOnes_or] at r
    exact r.symm

def start : List Sig := 0 :: BitVec.allOnes 32 :: raw

def operate (isOr : Bool) (a b : Sig) : Sig :=
  if isOr then a ||| b else a &&& b

def produced : List Sig → List Sig
  | [] => []
  | a :: w => w.flatMap (fun b => [a &&& b, a ||| b]) ++ produced w

def choices (w : List Sig) : List Sig := ((produced w).filter fun v => !w.contains v).eraseDups

theorem produced_op (o : Bool) {w : List Sig} {a b : Sig}
    (ha : a ∈ w) (hb : b ∈ w) (hab : a ≠ b) : operate o a b ∈ produced w := by
  induction w with
  | nil => simp at ha
  | cons a₀ w ih =>
    rw [produced, List.mem_append]
    rcases List.mem_cons.mp ha with hca | hta
    · subst a₀
      have hb := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      exact Or.inl (List.mem_flatMap.mpr ⟨b,hb,by cases o <;> simp [operate]⟩)
    · rcases List.mem_cons.mp hb with hcb | htb
      · subst a₀
        exact Or.inl (List.mem_flatMap.mpr ⟨a,hta,by
          cases o <;> simp [operate, BitVec.and_comm, BitVec.or_comm]⟩)
      · exact Or.inr (ih hta htb)

theorem op_choice {w : List Sig} (o : Bool) {a b : Sig} (ha : a ∈ w) (hb : b ∈ w)
    (new : operate o a b ∉ w) : operate o a b ∈ choices w := by
  have ne : a ≠ b := by
    rintro rfl
    cases o <;> simp [operate, ha] at new
  simp [choices, new, produced_op o ha hb ne]

inductive Run : ℕ → List Sig → List Sig → Prop where
  | done (w : List Sig) : Run 0 w w
  | add {n : ℕ} {w final : List Sig} {v : Sig} :
      v ∈ choices w → Run n (v :: w) final → Run (n+1) w final

end TwoOutputStructural

namespace TwoOutputStructural

theorem completionFromOr (a : Sig) (mono : monotone a) (h : a ||| G = H) :
    a = U ∨ a = H := by
  apply completion a mono
  · intro r on
    have e := congrArg (fun s => bit s r) h
    simp only [bit, BitVec.getLsbD_or] at e
    change a.getLsbD r.val = true at on
    rw [on, Bool.true_or] at e
    change H.getLsbD r.val = true
    exact e.symm
  · intro r hon goff
    have e := congrArg (fun s => bit s r) h
    simp only [bit, BitVec.getLsbD_or] at e
    change H.getLsbD r.val = true at hon
    change G.getLsbD r.val = false at goff
    change a.getLsbD r.val = true
    simpa only [goff, Bool.or_false, hon] using e

end TwoOutputStructural

namespace TwoOutputPairReplay
open TwoOutputNormalization TwoOutputStructural


def sliceRows (high : Bool) : List Nat :=
  (List.range 32).map fun r => r % 4 + (if high then 4 else 0) + (r / 4) * 8

def slice (high : Bool) (v : BitVec 64) : Sig :=
  (SignalProjection.sample (sliceRows high) v).cast (by simp [sliceRows])

def sig (v : BitVec 64) : Pair := (slice false v, slice true v)

private theorem slice_bit (high : Bool) (v : BitVec 64) (i : Nat) (hi : i < 32) :
    (slice high v).getLsbD i = v.getLsbD (i % 4 + (if high then 4 else 0) + (i / 4) * 8) := by
  have h : i < (sliceRows high).length := by simpa [sliceRows] using hi
  rw [slice, BitVec.getLsbD_cast, SignalProjection.sample_bit _ _ _ h]
  simp [sliceRows]

private theorem slice_op (high d : Bool) (a b : BitVec 64) :
    slice high (packedOp d a b) = operate d (slice high a) (slice high b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases d <;> simp [slice_bit _ _ i hi, packedOp, operate]

theorem sig_op (d : Bool) (a b : BitVec 64) :
    sig (packedOp d a b) = combine d (sig a) (sig b) := by
  apply Prod.ext
  · cases d <;> exact slice_op false _ _ _
  · cases d <;> exact slice_op true _ _ _

theorem sig_varying : sig (TwoOutputSplit.initial 2) = varying := by decide +kernel

theorem sig_target : sig (12144141665741348864 : BitVec 64) = targets := by decide +kernel

theorem sig_cofactor : sig CofactorInputs.output = independent G := by decide +kernel

theorem independent_op (d : Bool) (a b : Sig) :
    combine d (independent a) (independent b) = independent (operate d a b) := by
  cases d <;> rfl


def Covered (w : List (BitVec 64)) (bank : List Sig) : Prop :=
  ∀ s ∈ w, ∃ v ∈ bank, sig s = independent v

private theorem initial_independent : ∀ k : Fin 16, k.val ∈ TwoOutputSplit.cleanBase 2 →
    (sig (TwoOutputSplit.initial k.val)).1 ∈ start ∧
    sig (TwoOutputSplit.initial k.val) = independent (sig (TwoOutputSplit.initial k.val)).1 := by
  decide +kernel

theorem initial_covered : Covered ((TwoOutputSplit.cleanBase 2).map TwoOutputSplit.initial) start := by
  intro s hs
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
  have hb : k < 16 := by
    have hb := List.mem_of_mem_filter hk
    unfold TwoOutputSplit.base at hb
    simp at hb
    omega
  have h := initial_independent ⟨k, hb⟩ hk
  exact ⟨_, h.1, h.2⟩

theorem compress_run {n : Nat} {w final : List (BitVec 64)} (h : TwoOutputSplit.Run n w final)
    (bank : List Sig) (hc : Covered w bank) :
    ∃ k ≤ n, ∃ endBank, TwoOutputStructural.Run k bank endBank ∧ Covered final endBank := by
  induction h generalizing bank with
  | nil w => exact ⟨0, by omega, bank, TwoOutputStructural.Run.done _, hc⟩
  | @cons n w final a b o ha hb tail ih =>
      obtain ⟨u, hu, hsu⟩ := hc a ha
      obtain ⟨v, hv, hsv⟩ := hc b hb
      let z := operate o u v
      have step : sig (packedOp o a b) = independent z := by
        rw [sig_op, hsu, hsv, independent_op]
      by_cases present : z ∈ bank
      · have next : Covered (packedOp o a b :: w) bank := by
          intro s hs
          rcases List.mem_cons.mp hs with rfl | hm
          · exact ⟨z, present, step⟩
          · exact hc s hm
        obtain ⟨k, hk, endBank, run, covers⟩ := ih bank next
        exact ⟨k, by omega, endBank, run, covers⟩
      · have next : Covered (packedOp o a b :: w) (z :: bank) := by
          intro s hs
          rcases List.mem_cons.mp hs with rfl | hm
          · exact ⟨z, by simp, step⟩
          · obtain ⟨x, hx, he⟩ := hc s hm
            exact ⟨x, List.mem_cons_of_mem _ hx, he⟩
        obtain ⟨k, hk, endBank, run, covers⟩ := ih (z :: bank) next
        exact ⟨k+1, by omega, endBank, TwoOutputStructural.Run.add (op_choice o hu hv present) run, covers⟩

theorem core_replay {n : Nat} {core : List (BitVec 64)}
    (h : TwoOutputSplit.Run n ((TwoOutputSplit.cleanBase 2).map TwoOutputSplit.initial) core)
    (hg : CofactorInputs.output ∈ core) :
    ∃ k ≤ n, ∃ bank, TwoOutputStructural.Run k start bank ∧ Covered core bank ∧ G ∈ bank := by
  obtain ⟨k, hk, bank, run, covers⟩ := compress_run h start initial_covered
  obtain ⟨v, hv, he⟩ := covers _ hg
  rw [sig_cofactor] at he
  have e : G = v := congrArg Prod.fst he
  exact ⟨k, hk, bank, run, covers, e.symm ▸ hv⟩

inductive PairRun : Nat → List Pair → List Pair → Prop
  | nil (bank) : PairRun 0 bank bank
  | cons {n : Nat} {bank result : List Pair} {a b : Pair}
      (o : Bool) (ha : a ∈ bank) (hb : b ∈ bank)
      (tail : PairRun n (combine o a b :: bank) result) : PairRun (n+1) bank result

theorem map_run {n : Nat} {w final : List (BitVec 64)} (h : TwoOutputSplit.Run n w final) :
    PairRun n (w.map sig) (final.map sig) := by
  induction h with
  | nil w => exact PairRun.nil _
  | @cons n w final a b o ha hb tail ih =>
      rw [List.map_cons, sig_op] at ih
      exact PairRun.cons (a := sig a) (b := sig b) o
        (List.mem_map.mpr ⟨a, ha, rfl⟩) (List.mem_map.mpr ⟨b, hb, rfl⟩) ih

theorem PairRun.weaken {n : Nat} {w final : List Pair} (h : PairRun n w final)
    (larger : List Pair) (hsub : w ⊆ larger) : ∃ result, PairRun n larger result ∧ final ⊆ result := by
  induction h generalizing larger with
  | nil w => exact ⟨larger, PairRun.nil _, hsub⟩
  | @cons n w final a b op ha hb tail ih =>
      have sub : combine op a b :: w ⊆ combine op a b :: larger := by
        intro v hv
        rcases List.mem_cons.mp hv with he | hm
        · exact List.mem_cons.mpr (Or.inl he)
        · exact List.mem_cons_of_mem _ (hsub hm)
      obtain ⟨result, run, covers⟩ := ih _ sub
      exact ⟨result, PairRun.cons op (hsub ha) (hsub hb) run, covers⟩

theorem exterior_replay {n : Nat} {core final : List (BitVec 64)} {bank : List Sig}
    (h : TwoOutputSplit.Run n (core ++ [TwoOutputSplit.initial 2]) final)
    (hc : Covered core bank) :
    ∃ result, PairRun n (varying :: bank.map independent) result ∧ final.map sig ⊆ result := by
  apply (map_run h).weaken
  intro x hx
  simp only [List.map_append, List.map_singleton, sig_varying] at hx
  rcases List.mem_append.mp hx with hm | hv
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    obtain ⟨v, hv, he⟩ := hc u hu
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hv, he.symm⟩)
  · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hv))

theorem both_replays {n m : Nat} {core final : List (BitVec 64)}
    (inRun : TwoOutputSplit.Run n ((TwoOutputSplit.cleanBase 2).map TwoOutputSplit.initial) core)
    (cofactor : CofactorInputs.output ∈ core)
    (outRun : TwoOutputSplit.Run m (core ++ [TwoOutputSplit.initial 2]) final)
    (target : (12144141665741348864 : BitVec 64) ∈ final) :
    ∃ k ≤ n, ∃ bank result, TwoOutputStructural.Run k start bank ∧ G ∈ bank ∧
      PairRun m (varying :: bank.map independent) result ∧ targets ∈ result := by
  obtain ⟨k, hk, bank, hr, covers, hg⟩ := core_replay inRun cofactor
  obtain ⟨result, pr, sub⟩ := exterior_replay outRun covers
  have ht : sig (12144141665741348864 : BitVec 64) ∈ final.map sig :=
    List.mem_map.mpr ⟨_, target, rfl⟩
  rw [sig_target] at ht
  exact ⟨k, hk, bank, result, hr, hg, pr, sub ht⟩

end TwoOutputPairReplay

namespace ProjectedCore

abbrev Sig := BitVec 9

def G : Sig := 84
def U : Sig := 222
def H : Sig := 222
def raw : List Sig := [255,351,406,484,504]

def start : List Sig := 0 :: BitVec.allOnes 9 :: raw

def operate (isOr : Bool) (a b : Sig) : Sig :=
  if isOr then a ||| b else a &&& b

def produced : List Sig → List Sig
  | [] => []
  | a :: w => w.flatMap (fun b => [a &&& b, a ||| b]) ++ produced w

def choices (w : List Sig) : List Sig := ((produced w).filter fun v => !w.contains v).eraseDups

theorem produced_op (o : Bool) {w : List Sig} {a b : Sig}
    (ha : a ∈ w) (hb : b ∈ w) (hab : a ≠ b) : operate o a b ∈ produced w := by
  induction w with
  | nil => simp at ha
  | cons a₀ w ih =>
    rw [produced, List.mem_append]
    rcases List.mem_cons.mp ha with hca | hta
    · subst a₀
      have hb := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      exact Or.inl (List.mem_flatMap.mpr ⟨b,hb,by cases o <;> simp [operate]⟩)
    · rcases List.mem_cons.mp hb with hcb | htb
      · subst a₀
        exact Or.inl (List.mem_flatMap.mpr ⟨a,hta,by
          cases o <;> simp [operate, BitVec.and_comm, BitVec.or_comm]⟩)
      · exact Or.inr (ih hta htb)

theorem op_choice {w : List Sig} (o : Bool) {a b : Sig} (ha : a ∈ w) (hb : b ∈ w)
    (new : operate o a b ∉ w) : operate o a b ∈ choices w := by
  have ne : a ≠ b := by
    rintro rfl
    cases o <;> simp [operate, ha] at new
  simp [choices, new, produced_op o ha hb ne]

inductive Run : ℕ → List Sig → List Sig → Prop where
  | done (w : List Sig) : Run 0 w w
  | add {n : ℕ} {w final : List Sig} {v : Sig} :
      v ∈ choices w → Run n (v :: w) final → Run (n+1) w final

def found (w : List Sig) : Bool := w.contains G && (w.contains U || w.contains H)
def touched (w : List Sig) : Bool := w.contains G || w.contains U || w.contains H
def special : List Sig := [G,U,H]

def canMake (v : Sig) : List Sig → Bool
  | [] => false
  | a :: w => (w.any fun b => (a &&& b == v) || (a ||| b == v)) || canMake v w

theorem canMake_ok (v : Sig) (w : List Sig) : canMake v w = true ↔ v ∈ produced w := by
  induction w with
  | nil => simp [canMake, produced]
  | cons a w ih =>
    simp only [canMake, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, ih,
      produced, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false]
    aesop

def restricted (w : List Sig) : List Sig := special.filter fun v => canMake v w && !w.contains v

theorem restricted_mem {w : List Sig} {v : Sig} (step : v ∈ choices w) (target : v ∈ special) :
    v ∈ restricted w := by
  have h := List.mem_filter.1 (List.mem_eraseDups.1 step)
  apply List.mem_filter.mpr
  refine ⟨target, ?_⟩
  simp only [Bool.and_eq_true]
  exact ⟨(canMake_ok v w).2 h.1, h.2⟩

def selected (n : ℕ) (w : List Sig) : List Sig :=
  if n == 0 || (n == 1 && !touched w) then restricted w else choices w

def search : ℕ → List Sig → Bool
  | 0, w => found w
  | n+1, w => found w || ((n != 0 || touched w) &&
      ((selected n w).any fun v => search n (v :: w)))

theorem priorHit {w : List Sig} {v : Sig} (h : found (v :: w) = true) : touched w = true := by
  by_contra hn
  have hn' : touched w = false := by simpa using hn
  simp only [found, List.contains_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  simp only [touched, Bool.or_eq_false_iff] at hn'
  have hvg := h.1.resolve_right (fun e => Bool.noConfusion (hn'.1.1.symm.trans e))
  rcases h.2 with hu | hh
  · have hv := hu.resolve_right (fun e => Bool.noConfusion (hn'.1.2.symm.trans e))
    exact (show G ≠ U by decide) (hvg.trans hv.symm)
  · have hv := hh.resolve_right (fun e => Bool.noConfusion (hn'.2.symm.trans e))
    exact (show G ≠ H by decide) (hvg.trans hv.symm)

theorem irrelevant {w : List Sig} {v : Sig} (hv : v ∉ special) :
    found (v :: w) = found w ∧ touched (v :: w) = touched w := by
  have hG : G ≠ v := by intro eq; exact hv (by simp [special,eq])
  have hU : U ≠ v := by intro eq; exact hv (by simp [special,eq])
  have hH : H ≠ v := by intro eq; exact hv (by simp [special,eq])
  simp [found,touched,hG,hU,hH]

theorem searchComplete {n fuel : ℕ} {w final : List Sig} (h : Run n w final)
    (bound : n ≤ fuel) (covers : found final = true) : search fuel w = true := by
  induction h generalizing fuel with
  | done w => cases fuel <;> simp [search,covers]
  | @add n w final v hv step ih =>
    obtain ⟨k,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1,by omega⟩
    by_cases present : found w = true
    · simp [search, present]
    have cond1 : (k != 0 || touched w) = true := by
      by_cases he : k = 0
      · subst k
        have e : n = 0 := by omega
        subst n
        cases step
        simpa using priorHit covers
      · simp [he]
    have vs : v ∈ selected k w := by
      unfold selected
      split
      · rename_i sel
        apply restricted_mem hv
        by_contra hv'
        have absent := irrelevant (w := w) hv'
        simp only [Bool.or_eq_true, Bool.and_eq_true] at sel
        rcases sel with hk | hk
        · simp only [beq_iff_eq] at hk
          have nn : n = 0 := by omega
          subst n
          cases step
          exact present (absent.1 ▸ covers)
        · have k1 : k = 1 := beq_iff_eq.mp hk.1
          have unhit : touched w = false := by simpa using hk.2
          have nn : n ≤ 1 := by omega
          cases step with
          | done => exact present (absent.1 ▸ covers)
          | @add m _ _ _ vv tail =>
            have e : m = 0 := by omega
            subst m
            cases tail
            have earlier := priorHit covers
            simp [absent.2, unhit] at earlier
      · exact hv
    have hf : (selected k w).any (fun v => search k (v :: w)) = true :=
      List.any_eq_true.mpr ⟨v, vs, ih (by omega) covers⟩
    simp [search, cond1, hf]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch0 : search 5 ((95 : Sig) :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch1 : search 5 ((150 : Sig) :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch2 : search 5 ((228 : Sig) :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch3 : search 5 ((248 : Sig) :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch4 : search 5 ((278 : Sig) :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch5 : search 5 ((479 : Sig) :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch6 : search 5 ((324 : Sig) :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch7_0 : search 4 ((88 : Sig) :: 344 :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch7_1 : search 4 ((272 : Sig) :: 344 :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch7_2 : search 4 ((478 : Sig) :: 344 :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch7_3 : search 4 ((320 : Sig) :: 344 :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch7_4 : search 4 ((508 : Sig) :: 344 :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch7_5 : search 4 ((95 : Sig) :: 344 :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch7_6 : search 4 ((150 : Sig) :: 344 :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch7_7 : search 4 ((228 : Sig) :: 344 :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch7_8 : search 4 ((248 : Sig) :: 344 :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch7_9 : search 4 ((278 : Sig) :: 344 :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch7_10 : search 4 ((479 : Sig) :: 344 :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch7_11 : search 4 ((324 : Sig) :: 344 :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch7_12 : search 4 ((388 : Sig) :: 344 :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch7_13 : search 4 ((502 : Sig) :: 344 :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch7_14 : search 4 ((400 : Sig) :: 344 :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch7_15 : search 4 ((510 : Sig) :: 344 :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch7_16 : search 4 ((480 : Sig) :: 344 :: start) = false := by decide +kernel

private theorem branch7Opts : selected 4 (344 :: start) = [88, 272, 478, 320, 508, 95, 150, 228, 248, 278, 479, 324, 388, 502, 400, 510, 480] := by decide +kernel
private theorem branch7Found : found (344 :: start) = false := by decide +kernel

theorem branch7 : search 5 ((344 : Sig) :: start) = false := by
  rw [search, branch7Opts, branch7Found]
  simp only [List.any_cons, List.any_nil, branch7_0, branch7_1, branch7_2, branch7_3, branch7_4, branch7_5, branch7_6, branch7_7, branch7_8, branch7_9, branch7_10, branch7_11, branch7_12, branch7_13, branch7_14, branch7_15, branch7_16, Bool.false_or, Bool.and_false]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch8 : search 5 ((388 : Sig) :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch9 : search 5 ((502 : Sig) :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch10 : search 5 ((400 : Sig) :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch11 : search 5 ((510 : Sig) :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch12 : search 5 ((480 : Sig) :: start) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branch13 : search 5 ((508 : Sig) :: start) = false := by decide +kernel

private theorem options : selected 5 start = [95, 150, 228, 248, 278, 479, 324, 344, 388, 502, 400, 510, 480, 508] := by decide +kernel
private theorem notFound : found start = false := by decide +kernel

theorem closedReject : search 6 start = false := by
  rw [search, options, notFound]
  simp only [List.any_cons, List.any_nil, branch0, branch1, branch2, branch3, branch4, branch5, branch6, branch7, branch8, branch9, branch10, branch11, branch12, branch13, Bool.false_or, Bool.and_false]

theorem noCommonBank {n : Nat} {w : List Sig} (h : Run n start w) (budget : n ≤ 6) :
    ¬ (G ∈ w ∧ (U ∈ w ∨ H ∈ w)) := by
  intro success
  have hfound : found w = true := by simpa [found] using success
  have yes := searchComplete h budget hfound
  rw [closedReject] at yes
  contradiction


end ProjectedCore

namespace TwoOutputAbstractBounds
open TwoOutputStructural

def coreImage (s : Sig) : ProjectedCore.Sig :=
  SignalProjection.sample SignalProjection.jointRows s

private theorem coreImage_op (o : Bool) (a b : Sig) :
    coreImage (operate o a b) = ProjectedCore.operate o (coreImage a) (coreImage b) := by
  cases o <;> simp [coreImage, operate, ProjectedCore.operate,
    SignalProjection.sample_and, SignalProjection.sample_or] <;> rfl

private theorem generated_pair {v : Sig} {w : List Sig} (h : v ∈ produced w) :
    ∃ a ∈ w, ∃ b ∈ w, ∃ o, v = operate o a b := by
  induction w with
  | nil => simp [produced] at h
  | cons a w ih =>
      rw [produced, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
        refine ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ hb, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with e | e
        · exact ⟨false, e⟩
        · exact ⟨true, e⟩
      · obtain ⟨x, hx, y, hy, o, he⟩ := ih h
        exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, o, he⟩

private theorem from_choices {v : Sig} {w : List Sig} (h : v ∈ choices w) :
    v ∈ produced w := (List.mem_filter.mp (by simpa only [choices, List.mem_eraseDups] using h)).1

private theorem projectRun {n : Nat} {w final : List Sig} (h : Run n w final)
    (bank : List ProjectedCore.Sig) (available : ∀ v ∈ w, coreImage v ∈ bank) :
    ∃ k ≤ n, ∃ out, ProjectedCore.Run k bank out ∧ ∀ v ∈ final, coreImage v ∈ out := by
  induction h generalizing bank with
  | done w => exact ⟨0, by simp, bank, ProjectedCore.Run.done bank, available⟩
  | @add n w final v hval tail ih =>
      by_cases previously : coreImage v ∈ bank
      · obtain ⟨k, hk, out, hr, ha⟩ := ih bank (by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact previously
          · exact available u hu)
        exact ⟨k, by omega, out, hr, ha⟩
      · obtain ⟨a, ha, b, hb, o, he⟩ := generated_pair (from_choices hval)
        have op : coreImage v = ProjectedCore.operate o (coreImage a) (coreImage b) := by
          rw [he, coreImage_op]
        have hnew : ProjectedCore.operate o (coreImage a) (coreImage b) ∉ bank := by
          rw [← op]
          exact previously
        have hstep : coreImage v ∈ ProjectedCore.choices bank := by
          rw [op]
          exact ProjectedCore.op_choice o (available _ ha) (available _ hb) hnew
        obtain ⟨k, hk, out, hr, hav⟩ := ih (coreImage v :: bank) (by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (available u hu))
        exact ⟨k + 1, by omega, out, ProjectedCore.Run.add hstep hr, hav⟩

private theorem start_image : start.map coreImage = ProjectedCore.start := by decide +kernel

theorem no_full_common_bank {n : Nat} {w : List Sig} (h : Run n start w) (cap : n ≤ 6) :
    ¬ (G ∈ w ∧ (U ∈ w ∨ H ∈ w)) := by
  intro found
  obtain ⟨k, hk, out, run, avail⟩ := projectRun h ProjectedCore.start (by
    intro s hs
    rw [← start_image]
    exact List.mem_map.mpr ⟨s,hs,rfl⟩)
  apply ProjectedCore.noCommonBank run (by omega)
  constructor
  · have hG := avail _ found.1
    have e : coreImage G = ProjectedCore.G := by decide +kernel
    rwa [e] at hG
  · rcases found.2 with hu | hh
    · have e : coreImage U = ProjectedCore.U := by decide +kernel
      exact Or.inl (by simpa only [e] using avail _ hu)
    · have e : coreImage H = ProjectedCore.H := by decide +kernel
      exact Or.inr (by simpa only [e] using avail _ hh)

private theorem monoOp (a b : Sig) (o : Bool) (ma : monotone a) (mb : monotone b) :
    monotone (operate o a b) := by
  intro r s le hr
  cases o
  · change ((a &&& b).getLsbD r.val = true) at hr
    change ((a &&& b).getLsbD s.val = true)
    simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hr ⊢
    exact ⟨ma _ _ le hr.1, mb _ _ le hr.2⟩
  · change ((a ||| b).getLsbD r.val = true) at hr
    change ((a ||| b).getLsbD s.val = true)
    simp only [BitVec.getLsbD_or, Bool.or_eq_true] at hr ⊢
    exact hr.imp (ma _ _ le) (mb _ _ le)

private theorem startMono : ∀ v ∈ start, monotone v := by
  intro v hv
  simp only [start, raw, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold monotone inputLE bit <;> decide +kernel

private theorem runMono {n : Nat} {w final : List Sig} (h : Run n w final)
    (m : ∀ v ∈ w, monotone v) : ∀ v ∈ final, monotone v := by
  induction h with
  | done w => exact m
  | @add n w final v hval tail ih =>
      apply ih
      intro u mem
      rcases List.mem_cons.mp mem with rfl | mem
      · obtain ⟨a, ha, b, hb, o, he⟩ := generated_pair (from_choices hval)
        rw [he]
        exact monoOp _ _ _ (m _ ha) (m _ hb)
      · exact m _ mem

theorem bank_monotone {n : Nat} {w : List Sig} (run : Run n start w) :
    ∀ v ∈ w, monotone v := runMono run startMono

end TwoOutputAbstractBounds

namespace OuterSymbolic



structure Gate where
  isOr : Bool
  left : Nat
  right : Nat
  deriving DecidableEq

def Gate.legalAt (g : Gate) (j : Nat) : Prop := g.left < j + 2 ∧ g.right ≤ g.left

def LegalFrom : Nat → List Gate → Prop
  | _, [] => True
  | j, g :: gs => g.legalAt j ∧ LegalFrom (j + 1) gs

def Legal (gs : List Gate) : Prop := LegalFrom 0 gs

instance (g : Gate) (j : Nat) : Decidable (g.legalAt j) := by
  unfold Gate.legalAt
  infer_instance

instance legalFromDecidable (j : Nat) (gs : List Gate) : Decidable (LegalFrom j gs) := by
  induction gs generalizing j with
  | nil => exact isTrue trivial
  | cons g gs ih =>
    letI := ih (j+1)
    exact inferInstanceAs (Decidable (g.legalAt j ∧ LegalFrom (j+1) gs))

instance (gs : List Gate) : Decidable (Legal gs) := legalFromDecidable 0 gs

def readSource {α : Type} (zero : α) (atoms : Nat → α) (stock : List α)
    (j side tag : Nat) : α :=
  if tag = 1 then atoms (2 * j + side) else stock.getD tag zero

def gateValue {α : Type} (zero : α) (op : Bool → α → α → α)
    (atoms : Nat → α) (stock : List α) (j : Nat) (g : Gate) : α :=
  op g.isOr (readSource zero atoms stock j 0 g.left)
    (readSource zero atoms stock j 1 g.right)

def runFrom {α : Type} (zero : α) (op : Bool → α → α → α) (atoms : Nat → α) :
    Nat → List α → List Gate → List α
  | _, stock, [] => stock
  | j, stock, g :: gs =>
    runFrom zero op atoms (j + 1) (stock ++ [gateValue zero op atoms stock j g]) gs

def eval {α : Type} (zero varying : α) (op : Bool → α → α → α)
    (atoms : Nat → α) (gates : List Gate) : α :=
  (runFrom zero op atoms 0 [varying, zero] gates).getLastD zero


inductive Run {α : Type} (op : Bool → α → α → α) : Nat → List α → List α → Prop where
  | nil (bank : List α) : Run op 0 bank bank
  | cons {n : Nat} {bank final : List α} {a b : α}
      (isOr : Bool) (ha : a ∈ bank) (hb : b ∈ bank)
      (tail : Run op n (op isOr a b :: bank) final) : Run op (n + 1) bank final

theorem runFrom_congr_atoms {α : Type} (zero : α) (op : Bool → α → α → α)
    {atoms atoms' : Nat → α} (gates : List Gate) (j : Nat) (stock : List α)
    (agree : ∀ i, 2 * j ≤ i → atoms i = atoms' i) :
    runFrom zero op atoms j stock gates = runFrom zero op atoms' j stock gates := by
  induction gates generalizing j stock with
  | nil => rfl
  | cons g gs ih =>
    have hv : gateValue zero op atoms stock j g = gateValue zero op atoms' stock j g := by
      simp only [gateValue, readSource, Nat.add_zero]
      rw [agree (2*j) le_rfl, agree (2*j+1) (by omega)]
    simp only [runFrom, hv]
    exact ih (j+1) _ (fun i hi => agree i (by omega))

private def Represented {α : Type} (zero : α) (basis stock : List α) (v : α) : Prop :=
  v ∈ basis ∨ ∃ k < stock.length, k ≠ 1 ∧ stock.getD k zero = v


private structure Operand {α : Type} (zero : α) (basis stock : List α) (v : α) where
  tag : Nat
  atom : α
  bound : tag < stock.length
  authorized : atom ∈ basis
  read : (if tag = 1 then atom else stock.getD tag zero) = v

private theorem represented_operand {α : Type} {zero v : α} {basis stock : List α}
    (hz : zero ∈ basis) (hlen : 1 < stock.length) (h : Represented zero basis stock v) :
    Nonempty (Operand zero basis stock v) := by
  rcases h with hb | ⟨k,hk,ne,read⟩
  · exact ⟨⟨1,v,hlen,hb,by simp⟩⟩
  · exact ⟨⟨k,zero,hk,hz,by simpa [ne] using read⟩⟩

private theorem extend_represented {α : Type} (zero v : α) {basis stock : List α}
    {w : α} (h : Represented zero basis stock w) :
    Represented zero basis (stock ++ [v]) w := by
  rcases h with hb | ⟨k,hk,ne,hval⟩
  · exact Or.inl hb
  · refine Or.inr ⟨k, by simp; omega, ne, ?_⟩
    rwa [List.getD_append _ _ _ _ hk]

private theorem appended_represented {α : Type} (zero v : α) {basis stock : List α}
    (hlen : 1 < stock.length) : Represented zero basis (stock ++ [v]) v := by
  refine Or.inr ⟨stock.length, by simp, by omega, ?_⟩
  simp

private def withAtoms {α : Type} (atoms : Nat → α) (j : Nat) (a b : α) : Nat → α :=
  Function.update (Function.update atoms (2*j) a) (2*j+1) b

private theorem withAtoms_allowed {α : Type} {basis : List α} {atoms : Nat → α}
    (hh : ∀ i, atoms i ∈ basis) {a b : α} (ha : a ∈ basis) (hb : b ∈ basis) (j i : Nat) :
    withAtoms atoms j a b i ∈ basis := by
  unfold withAtoms
  by_cases he : i = 2*j+1
  · subst i
    simpa using hb
  · rw [Function.update_of_ne he]
    by_cases hf : i = 2*j
    · subst i
      simpa using ha
    · rw [Function.update_of_ne hf]
      exact hh i

private theorem withAtoms_later {α : Type} (atoms : Nat → α) (j : Nat) (a b : α)
    (i : Nat) (hi : 2*(j+1) ≤ i) : withAtoms atoms j a b i = atoms i := by
  simp only [withAtoms, Function.update_of_ne (show i ≠ 2*j+1 by omega),
    Function.update_of_ne (show i ≠ 2*j by omega)]

private theorem ordered_gate {α : Type} (zero : α) (op : Bool → α → α → α)
    (comm : ∀ o a b, op o a b = op o b a) {basis stock : List α} {a b : α}
    (x : Operand zero basis stock a) (y : Operand zero basis stock b)
    (o : Bool) (j : Nat) (hlen : stock.length = j + 2) :
    ∃ g : Gate, ∃ left right : α,
      g.legalAt j ∧ left ∈ basis ∧ right ∈ basis ∧
      ∀ atoms, gateValue zero op (withAtoms atoms j left right) stock j g = op o a b := by
  have hx (atoms : Nat → α) (b' : α) :
      readSource zero (withAtoms atoms j x.atom b') stock j 0 x.tag = a := by
    have e : 2*j ≠ 2*j+1 := by omega
    simpa only [readSource, Nat.add_zero, withAtoms, Function.update_of_ne e,
      Function.update_self] using x.read
  have hy (atoms : Nat → α) (a' : α) :
      readSource zero (withAtoms atoms j a' y.atom) stock j 1 y.tag = b := by
    simpa only [readSource, withAtoms, Function.update_self] using y.read
  have hx' (atoms : Nat → α) (a' : α) :
      readSource zero (withAtoms atoms j a' x.atom) stock j 1 x.tag = a := by
    simpa only [readSource, withAtoms, Function.update_self] using x.read
  have hy' (atoms : Nat → α) (b' : α) :
      readSource zero (withAtoms atoms j y.atom b') stock j 0 y.tag = b := by
    have e : 2*j ≠ 2*j+1 := by omega
    simpa only [readSource, Nat.add_zero, withAtoms, Function.update_of_ne e,
      Function.update_self] using y.read
  by_cases sorted : y.tag ≤ x.tag
  · refine ⟨⟨o,x.tag,y.tag⟩,x.atom,y.atom,⟨hlen ▸ x.bound,sorted⟩,
      x.authorized,y.authorized,?_⟩
    intro atoms
    change op o (readSource zero (withAtoms atoms j x.atom y.atom) stock j 0 x.tag)
      (readSource zero (withAtoms atoms j x.atom y.atom) stock j 1 y.tag) = op o a b
    rw [hx, hy]
  · refine ⟨⟨o,y.tag,x.tag⟩,y.atom,x.atom,⟨hlen ▸ y.bound,Nat.le_of_lt (Nat.lt_of_not_ge sorted)⟩,
      y.authorized,x.authorized,?_⟩
    intro atoms
    change op o (readSource zero (withAtoms atoms j y.atom x.atom) stock j 0 y.tag)
      (readSource zero (withAtoms atoms j y.atom x.atom) stock j 1 x.tag) = op o a b
    rw [hy', hx', comm o b a]

private theorem extractFrom {α : Type} (zero : α) (op : Bool → α → α → α)
    (comm : ∀ o a b, op o a b = op o b a) (basis : List α) (hz : zero ∈ basis)
    {m : Nat} {bank final : List α} (r : Run op m bank final)
    {target : α} (reached : target ∈ final) (fresh : target ∉ bank)
    (j : Nat) (stock : List α) (hlen : stock.length = j+2)
    (cover : ∀ v ∈ bank, Represented zero basis stock v) :
    ∃ gates, gates.length ≤ m ∧ gates ≠ [] ∧ LegalFrom j gates ∧
      ∃ atoms : Nat → α, (∀ i, atoms i ∈ basis) ∧
        (runFrom zero op atoms j stock gates).getLastD zero = target := by
  classical
  induction r generalizing j stock with
  | nil bank => exact (fresh reached).elim
  | @cons n bank final a b o ha hb tail ih =>
    obtain ⟨lhs⟩ := represented_operand hz (by omega : 1 < stock.length) (cover a ha)
    obtain ⟨rhs⟩ := represented_operand hz (by omega : 1 < stock.length) (cover b hb)
    obtain ⟨gate,l,r,hgate,hl,hr,value⟩ := ordered_gate zero op comm lhs rhs o j hlen
    by_cases hit : op o a b = target
    · let atoms := withAtoms (fun _ => zero) j l r
      refine ⟨[gate],by simp,by simp,⟨hgate,trivial⟩,atoms,
        fun i => withAtoms_allowed (fun _ => hz) hl hr j i,?_⟩
      simp only [runFrom, atoms, value, hit]
      simp
    · have newFresh : target ∉ op o a b :: bank := by
        intro h
        rcases List.mem_cons.mp h with e | e
        · exact hit e.symm
        · exact fresh e
      have newLen : (stock ++ [op o a b]).length = (j+1)+2 := by simp; omega
      have newCover : ∀ v ∈ op o a b :: bank, Represented zero basis
          (stock ++ [op o a b]) v := by
        intro v hv
        rcases List.mem_cons.mp hv with e | e
        · subst v
          exact appended_represented zero _ (by omega)
        · exact extend_represented zero _ (cover v e)
      obtain ⟨gs,hgs,_,hlegal,atoms,hauth,hval⟩ :=
        ih reached newFresh (j+1) (stock ++ [op o a b]) newLen newCover
      let atoms' := withAtoms atoms j l r
      refine ⟨gate :: gs,by simp [hgs],by simp,⟨hgate,hlegal⟩,atoms',
        fun i => withAtoms_allowed hauth hl hr j i,?_⟩
      simp only [runFrom, atoms', value]
      rw [runFrom_congr_atoms zero op gs (j+1) _ (withAtoms_later atoms j l r)]
      exact hval

theorem extract {α : Type} (zero varying : α) (op : Bool → α → α → α)
    (comm : ∀ o a b, op o a b = op o b a) (basis : List α) (hz : zero ∈ basis)
    {m : Nat} {final : List α} (r : Run op m (varying :: basis) final)
    {target : α} (reached : target ∈ final) (fresh : target ∉ varying :: basis) :
    ∃ gates, gates.length ≤ m ∧ gates ≠ [] ∧ Legal gates ∧
      ∃ atoms : Nat → α, (∀ i, atoms i ∈ basis) ∧ eval zero varying op atoms gates = target := by
  apply extractFrom zero op comm basis hz r reached fresh 0 [varying,zero] (by simp)
  intro v hv
  rcases List.mem_cons.mp hv with e | e
  · subst v
    exact Or.inr ⟨0,by simp,by decide,rfl⟩
  · exact Or.inl e


end OuterSymbolic

namespace OuterSymbolic

open TwoOutputStructural

theorem fromPairRun {m : Nat} {bank final : List Pair}
    (r : TwoOutputPairReplay.PairRun m bank final) : Run combine m bank final := by
  induction r with
  | nil bank => exact Run.nil bank
  | cons o ha hb tail ih => exact Run.cons o ha hb ih

theorem extractPair {m : Nat} {bank : List Sig} {final : List Pair}
    (hz : 0 ∈ bank) (r : TwoOutputPairReplay.PairRun m (varying :: bank.map independent) final)
    (hit : targets ∈ final) :
    ∃ gates, gates.length ≤ m ∧ gates ≠ [] ∧ Legal gates ∧
      ∃ atoms : Nat → Pair, (∀ i, atoms i ∈ bank.map independent) ∧
        eval (independent 0) varying combine atoms gates = targets := by
  have fresh : targets ∉ varying :: bank.map independent := by
    intro hm
    rcases List.mem_cons.mp hm with e | e
    · exact (show targets ≠ varying by decide) e
    · obtain ⟨a,_,ha⟩ := List.mem_map.mp e
      have one : a = G := congrArg Prod.fst ha
      have two : a = H := congrArg Prod.snd ha
      exact (show G ≠ H by decide) (one.symm.trans two)
  have comm : ∀ o a b, combine o a b = combine o b a := by
    intro o a b
    cases o <;> simp [combine,BitVec.and_comm,BitVec.or_comm]
  exact extract (independent 0) varying combine comm (bank.map independent)
    (List.mem_map.mpr ⟨0,hz,rfl⟩) (fromPairRun r) hit fresh


end OuterSymbolic

namespace OuterNumeric

abbrev GateCode := Bool × Nat × Nat

def orAnd (isOr : Bool) (a b : Nat) : Nat := if isOr then a ||| b else a &&& b

def triangle (x : Nat) := x * (x + 1) / 2

def gateAt (digit : Nat) : GateCode :=
  let q := digit / 2
  let i := if q < 1 then 0 else if q < 3 then 1 else if q < 6 then 2 else if q < 10 then 3 else 4
  (digit % 2 == 1, i, q - triangle i)

def radix (j : Nat) : Nat := (j + 2) * (j + 3)

def place (m j : Nat) : Nat :=
  match m, j with
  | 4,0 => 7200
  | 4,1 => 600
  | 4,2 => 30
  | 3,0 => 240
  | 3,1 => 20
  | 2,0 => 12
  | _,_ => 1

def decode (m index : Nat) : List GateCode :=
  (List.range m).map fun j => gateAt (index / place m j % radix j)

def allMask : Nat := 2 ^ 256 - 1

def literal (i : Nat) : Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000].getD i 0

def read (bank : List Nat) (j side tag : Nat) : Nat :=
  if tag = 1 then literal (2 * j + side) else bank.getD tag 0

def evalFrom (j : Nat) (bank : List Nat) : List GateCode → Nat
  | [] => bank.getLastD 0
  | (o, a, b) :: tail =>
      evalFrom (j+1) (bank ++ [orAnd o (read bank j 0 a) (read bank j 1 b)]) tail

def shapeValue (shape : List GateCode) (x : Nat) : Nat := evalFrom 0 [x,0] shape

def atomic (i : Nat) : Nat := if i = 0 then 0 else if i = 1 then allMask else literal (i - 2)

def candidateCost (code : Nat) : Nat :=
  if code < 11 then 0 else if code < 211 then 1 else 2

def evalOne {α : Type} (op : Bool → α → α → α) (atom : Nat → α) (q : Nat) : α :=
  op (q % 2 == 1) (atom (q / 2 % 10)) (atom (q / 20 % 10))

def evalCandidate {α : Type} (op : Bool → α → α → α) (atom : Nat → α) (c : Nat) : α :=
  if c < 11 then atom (c - 1) else if c < 211 then evalOne op atom (c - 11)
  else
    let q := c - 211
    op (q % 2 == 1) (evalOne op atom (q / 20)) (atom (q / 2 % 10))

def check (m lo hi code : Nat) : Bool :=
  if code = 0 then lo == 0 || hi == allMask || lo == hi
  else decide (candidateCost code + 2 ≤ m) && (evalCandidate orAnd atomic code ||| lo) == hi

def checkPattern (m index code : Nat) : Bool :=
  let gs := decode m index
  check m (shapeValue gs 0) (shapeValue gs allMask) code

def checkCodes (m base : Nat) (codes : List Nat) : Bool :=
  codes.zipIdx.all fun (code, i) => checkPattern m (base + i) code

end OuterNumeric

namespace OuterNumeric

def cert1_0 : List Nat := [0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid1_0 : checkCodes 1 0 cert1_0 = true := by
  decide +kernel

def cert2_0 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid2_0 : checkCodes 2 0 cert2_0 = true := by
  decide +kernel

def cert3_0 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid3_0 : checkCodes 3 0 cert3_0 = true := by
  decide +kernel

def cert3_1 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid3_1 : checkCodes 3 240 cert3_1 = true := by
  decide +kernel

def cert3_2 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 155, 3, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid3_2 : checkCodes 3 480 cert3_2 = true := by
  decide +kernel

def cert3_3 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 161, 6, 6, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid3_3 : checkCodes 3 720 cert3_3 = true := by
  decide +kernel

def cert3_4 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid3_4 : checkCodes 3 960 cert3_4 = true := by
  decide +kernel

def cert3_5 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid3_5 : checkCodes 3 1200 cert3_5 = true := by
  decide +kernel

def cert4_0 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_0 : checkCodes 4 0 cert4_0 = true := by
  decide +kernel

def cert4_1 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_1 : checkCodes 4 600 cert4_1 = true := by
  decide +kernel

def cert4_2 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 159, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 199, 5, 0, 0, 0, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_2 : checkCodes 4 1200 cert4_2 = true := by
  decide +kernel

def cert4_3 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 205, 8, 0, 0, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_3 : checkCodes 4 1800 cert4_3 = true := by
  decide +kernel

def cert4_4 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_4 : checkCodes 4 2400 cert4_4 = true := by
  decide +kernel

def cert4_5 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_5 : checkCodes 4 3000 cert4_5 = true := by
  decide +kernel

def cert4_6 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_6 : checkCodes 4 3600 cert4_6 = true := by
  decide +kernel

def cert4_7 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_7 : checkCodes 4 4200 cert4_7 = true := by
  decide +kernel

def cert4_8 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 161, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 201, 6, 0, 0, 0, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_8 : checkCodes 4 4800 cert4_8 = true := by
  decide +kernel

def cert4_9 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 205, 8, 0, 0, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_9 : checkCodes 4 5400 cert4_9 = true := by
  decide +kernel

def cert4_10 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_10 : checkCodes 4 6000 cert4_10 = true := by
  decide +kernel

def cert4_11 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_11 : checkCodes 4 6600 cert4_11 = true := by
  decide +kernel

def cert4_12 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_12 : checkCodes 4 7200 cert4_12 = true := by
  decide +kernel

def cert4_13 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_13 : checkCodes 4 7800 cert4_13 = true := by
  decide +kernel

def cert4_14 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 159, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 199, 5, 0, 0, 0, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_14 : checkCodes 4 8400 cert4_14 = true := by
  decide +kernel

def cert4_15 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 205, 8, 0, 0, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_15 : checkCodes 4 9000 cert4_15 = true := by
  decide +kernel

def cert4_16 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_16 : checkCodes 4 9600 cert4_16 = true := by
  decide +kernel

def cert4_17 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_17 : checkCodes 4 10200 cert4_17 = true := by
  decide +kernel

def cert4_18 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_18 : checkCodes 4 10800 cert4_18 = true := by
  decide +kernel

def cert4_19 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_19 : checkCodes 4 11400 cert4_19 = true := by
  decide +kernel

def cert4_20 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 161, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 201, 6, 0, 0, 0, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_20 : checkCodes 4 12000 cert4_20 = true := by
  decide +kernel

def cert4_21 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 205, 8, 0, 0, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_21 : checkCodes 4 12600 cert4_21 = true := by
  decide +kernel

def cert4_22 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_22 : checkCodes 4 13200 cert4_22 = true := by
  decide +kernel

def cert4_23 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_23 : checkCodes 4 13800 cert4_23 = true := by
  decide +kernel

def cert4_24 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 155, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195, 3, 0, 3, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_24 : checkCodes 4 14400 cert4_24 = true := by
  decide +kernel

def cert4_25 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 155, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195, 3, 0, 3, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_25 : checkCodes 4 15000 cert4_25 = true := by
  decide +kernel

def cert4_26 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 155, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 195, 3, 0, 3, 0, 96, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 159, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 199, 5, 0, 96, 0, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 95, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_26 : checkCodes 4 15600 cert4_26 = true := by
  decide +kernel

def cert4_27 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 155, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 195, 3, 0, 3, 156, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 205, 8, 0, 156, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_27 : checkCodes 4 16200 cert4_27 = true := by
  decide +kernel

def cert4_28 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 155, 0, 0, 0, 155, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 1901, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1901, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_28 : checkCodes 4 16800 cert4_28 = true := by
  decide +kernel

def cert4_29 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 155, 0, 0, 0, 155, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 2395, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2395, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_29 : checkCodes 4 17400 cert4_29 = true := by
  decide +kernel

def cert4_30 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 155, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 195, 3, 0, 3, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 155, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 195, 3, 0, 3, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_30 : checkCodes 4 18000 cert4_30 = true := by
  decide +kernel

def cert4_31 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 155, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195, 3, 0, 3, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_31 : checkCodes 4 18600 cert4_31 = true := by
  decide +kernel

def cert4_32 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 115, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 115, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 155, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 195, 3, 0, 3, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 2305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 2309, 115, 0, 3, 0, 115, 115, 115, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_32 : checkCodes 4 19200 cert4_32 = true := by
  decide +kernel

def cert4_33 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 0, 7, 0, 0, 0, 136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 10, 0, 0, 0, 116, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 0, 0, 0, 3, 2705, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 0, 0, 0, 3, 3275, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 0, 155, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 195, 3, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 0, 116, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 10, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 3109, 155, 0, 3, 155, 3, 155, 155, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 195, 3, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 195, 3, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 195, 3, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 195, 3, 0, 3, 3, 3, 0, 0, 195, 3, 0, 3, 3, 3, 3, 3]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_33 : checkCodes 4 19800 cert4_33 = true := by
  decide +kernel

def cert4_34 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 155, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 195, 3, 0, 3, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 155, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 195, 3, 0, 3, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_34 : checkCodes 4 20400 cert4_34 = true := by
  decide +kernel

def cert4_35 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 155, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 195, 3, 0, 3, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 155, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 195, 3, 0, 3, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_35 : checkCodes 4 21000 cert4_35 = true := by
  decide +kernel

def cert4_36 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 205, 8, 8, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_36 : checkCodes 4 21600 cert4_36 = true := by
  decide +kernel

def cert4_37 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 205, 8, 8, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_37 : checkCodes 4 22200 cert4_37 = true := by
  decide +kernel

def cert4_38 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 163, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 205, 8, 8, 0, 0, 160, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 159, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 199, 5, 160, 0, 0, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_38 : checkCodes 4 22800 cert4_38 = true := by
  decide +kernel

def cert4_39 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 205, 8, 8, 0, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 205, 8, 8, 0, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_39 : checkCodes 4 23400 cert4_39 = true := by
  decide +kernel

def cert4_40 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 10, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 10, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 205, 8, 8, 0, 2385, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 10, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 10, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 10, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 2385, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 2386, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 2389, 119, 119, 0, 119, 0, 119, 119, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_40 : checkCodes 4 24000 cert4_40 = true := by
  decide +kernel

def cert4_41 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 10, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 10, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 205, 8, 8, 0, 2405, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 10, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 10, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 10, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 2405, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 2406, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 2409, 120, 120, 0, 120, 0, 120, 120, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_41 : checkCodes 4 24600 cert4_41 = true := by
  decide +kernel

def cert4_42 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 205, 8, 8, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_42 : checkCodes 4 25200 cert4_42 = true := by
  decide +kernel

def cert4_43 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 205, 8, 8, 0, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 205, 8, 8, 0, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_43 : checkCodes 4 25800 cert4_43 = true := by
  decide +kernel

def cert4_44 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 0, 7, 0, 0, 0, 142, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 10, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 0, 0, 163, 0, 2825, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 0, 0, 164, 0, 3281, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 10, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 205, 8, 8, 0, 161, 162, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 10, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 10, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 10, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 10, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 3229, 161, 161, 0, 161, 6, 161, 161, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 201, 6, 162, 0, 6, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 201, 6, 6, 0, 6, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 10, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 201, 6, 6, 0, 6, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 201, 6, 6, 0, 6, 6, 0, 0, 201, 6, 6, 0, 6, 6, 6, 6]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_44 : checkCodes 4 26400 cert4_44 = true := by
  decide +kernel

def cert4_45 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 205, 8, 8, 0, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 205, 8, 8, 0, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_45 : checkCodes 4 27000 cert4_45 = true := by
  decide +kernel

def cert4_46 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 205, 8, 8, 0, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 205, 8, 8, 0, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_46 : checkCodes 4 27600 cert4_46 = true := by
  decide +kernel

def cert4_47 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 205, 8, 8, 0, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 205, 8, 8, 0, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_47 : checkCodes 4 28200 cert4_47 = true := by
  decide +kernel

def cert4_48 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_48 : checkCodes 4 28800 cert4_48 = true := by
  decide +kernel

def cert4_49 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_49 : checkCodes 4 29400 cert4_49 = true := by
  decide +kernel

def cert4_50 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 159, 0, 159, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 199, 5, 1499, 5, 0, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 1499, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 199, 5, 0, 5, 0, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_50 : checkCodes 4 30000 cert4_50 = true := by
  decide +kernel

def cert4_51 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1505, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1506, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 205, 8, 1505, 8, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 1509, 75, 75, 0, 75, 0, 75, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_51 : checkCodes 4 30600 cert4_51 = true := by
  decide +kernel

def cert4_52 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 119, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_52 : checkCodes 4 31200 cert4_52 = true := by
  decide +kernel

def cert4_53 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_53 : checkCodes 4 31800 cert4_53 = true := by
  decide +kernel

def cert4_54 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 1505, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 1509, 75, 75, 0, 0, 75, 75, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_54 : checkCodes 4 32400 cert4_54 = true := by
  decide +kernel

def cert4_55 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 205, 8, 0, 8, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_55 : checkCodes 4 33000 cert4_55 = true := by
  decide +kernel

def cert4_56 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 1501, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1501, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_56 : checkCodes 4 33600 cert4_56 = true := by
  decide +kernel

def cert4_57 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 1502, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1502, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_57 : checkCodes 4 34200 cert4_57 = true := by
  decide +kernel

def cert4_58 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_58 : checkCodes 4 34800 cert4_58 = true := by
  decide +kernel

def cert4_59 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 75, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_59 : checkCodes 4 35400 cert4_59 = true := by
  decide +kernel

def cert4_60 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_60 : checkCodes 4 36000 cert4_60 = true := by
  decide +kernel

def cert4_61 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_61 : checkCodes 4 36600 cert4_61 = true := by
  decide +kernel

def cert4_62 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 159, 0, 159, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 199, 5, 1519, 5, 0, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 1519, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 199, 5, 0, 5, 0, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_62 : checkCodes 4 37200 cert4_62 = true := by
  decide +kernel

def cert4_63 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1525, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1526, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 205, 8, 1525, 8, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 1529, 76, 76, 0, 76, 0, 76, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_63 : checkCodes 4 37800 cert4_63 = true := by
  decide +kernel

def cert4_64 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 119, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_64 : checkCodes 4 38400 cert4_64 = true := by
  decide +kernel

def cert4_65 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_65 : checkCodes 4 39000 cert4_65 = true := by
  decide +kernel

def cert4_66 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 1525, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 1529, 76, 76, 0, 0, 76, 76, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_66 : checkCodes 4 39600 cert4_66 = true := by
  decide +kernel

def cert4_67 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 205, 8, 0, 8, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_67 : checkCodes 4 40200 cert4_67 = true := by
  decide +kernel

def cert4_68 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 1521, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1521, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_68 : checkCodes 4 40800 cert4_68 = true := by
  decide +kernel

def cert4_69 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 1522, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1522, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_69 : checkCodes 4 41400 cert4_69 = true := by
  decide +kernel

def cert4_70 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_70 : checkCodes 4 42000 cert4_70 = true := by
  decide +kernel

def cert4_71 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 76, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid4_71 : checkCodes 4 42600 cert4_71 = true := by
  decide +kernel

end OuterNumeric

namespace OuterNumeric

private theorem covered {m base : Nat} (codes : List Nat)
    (h : checkCodes m base codes = true) (i : Nat) (hi : i < codes.length) :
    ∃ c, checkPattern m (base+i) c = true := by
  let c := codes[i]
  have pair : (c,i) ∈ codes.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [c, hi])
  have h' : codes.zipIdx.all (fun (v,j) => checkPattern m (base+j) v) = true := h
  exact ⟨c, List.all_eq_true.mp h' (c,i) pair⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem blocks1 (b : Fin 1) (i : Nat) (hi : i < 6) :
    Exists fun c => checkPattern 1 (b.val * 6 + i) c = true := by
  fin_cases b
  · exact covered cert1_0 valid1_0 i hi

theorem hasCode1 (i : Nat) (hi : i < 6) :
    Exists fun c => checkPattern 1 i c = true := by
  let b : Fin 1 := ⟨i / 6, by omega⟩
  have rem : i % 6 < 6 := Nat.mod_lt _ (by decide)
  have split : b.val * 6 + i % 6 = i := by dsimp [b]; omega
  simpa only [split] using (blocks1 b (i % 6) rem)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem blocks2 (b : Fin 1) (i : Nat) (hi : i < 72) :
    Exists fun c => checkPattern 2 (b.val * 72 + i) c = true := by
  fin_cases b
  · exact covered cert2_0 valid2_0 i hi

theorem hasCode2 (i : Nat) (hi : i < 72) :
    Exists fun c => checkPattern 2 i c = true := by
  let b : Fin 1 := ⟨i / 72, by omega⟩
  have rem : i % 72 < 72 := Nat.mod_lt _ (by decide)
  have split : b.val * 72 + i % 72 = i := by dsimp [b]; omega
  simpa only [split] using (blocks2 b (i % 72) rem)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem blocks3 (b : Fin 6) (i : Nat) (hi : i < 240) :
    Exists fun c => checkPattern 3 (b.val * 240 + i) c = true := by
  fin_cases b
  · exact covered cert3_0 valid3_0 i hi
  · exact covered cert3_1 valid3_1 i hi
  · exact covered cert3_2 valid3_2 i hi
  · exact covered cert3_3 valid3_3 i hi
  · exact covered cert3_4 valid3_4 i hi
  · exact covered cert3_5 valid3_5 i hi

theorem hasCode3 (i : Nat) (hi : i < 1440) :
    Exists fun c => checkPattern 3 i c = true := by
  let b : Fin 6 := ⟨i / 240, by omega⟩
  have rem : i % 240 < 240 := Nat.mod_lt _ (by decide)
  have split : b.val * 240 + i % 240 = i := by dsimp [b]; omega
  simpa only [split] using (blocks3 b (i % 240) rem)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem blocks4 (b : Fin 72) (i : Nat) (hi : i < 600) :
    Exists fun c => checkPattern 4 (b.val * 600 + i) c = true := by
  fin_cases b
  · exact covered cert4_0 valid4_0 i hi
  · exact covered cert4_1 valid4_1 i hi
  · exact covered cert4_2 valid4_2 i hi
  · exact covered cert4_3 valid4_3 i hi
  · exact covered cert4_4 valid4_4 i hi
  · exact covered cert4_5 valid4_5 i hi
  · exact covered cert4_6 valid4_6 i hi
  · exact covered cert4_7 valid4_7 i hi
  · exact covered cert4_8 valid4_8 i hi
  · exact covered cert4_9 valid4_9 i hi
  · exact covered cert4_10 valid4_10 i hi
  · exact covered cert4_11 valid4_11 i hi
  · exact covered cert4_12 valid4_12 i hi
  · exact covered cert4_13 valid4_13 i hi
  · exact covered cert4_14 valid4_14 i hi
  · exact covered cert4_15 valid4_15 i hi
  · exact covered cert4_16 valid4_16 i hi
  · exact covered cert4_17 valid4_17 i hi
  · exact covered cert4_18 valid4_18 i hi
  · exact covered cert4_19 valid4_19 i hi
  · exact covered cert4_20 valid4_20 i hi
  · exact covered cert4_21 valid4_21 i hi
  · exact covered cert4_22 valid4_22 i hi
  · exact covered cert4_23 valid4_23 i hi
  · exact covered cert4_24 valid4_24 i hi
  · exact covered cert4_25 valid4_25 i hi
  · exact covered cert4_26 valid4_26 i hi
  · exact covered cert4_27 valid4_27 i hi
  · exact covered cert4_28 valid4_28 i hi
  · exact covered cert4_29 valid4_29 i hi
  · exact covered cert4_30 valid4_30 i hi
  · exact covered cert4_31 valid4_31 i hi
  · exact covered cert4_32 valid4_32 i hi
  · exact covered cert4_33 valid4_33 i hi
  · exact covered cert4_34 valid4_34 i hi
  · exact covered cert4_35 valid4_35 i hi
  · exact covered cert4_36 valid4_36 i hi
  · exact covered cert4_37 valid4_37 i hi
  · exact covered cert4_38 valid4_38 i hi
  · exact covered cert4_39 valid4_39 i hi
  · exact covered cert4_40 valid4_40 i hi
  · exact covered cert4_41 valid4_41 i hi
  · exact covered cert4_42 valid4_42 i hi
  · exact covered cert4_43 valid4_43 i hi
  · exact covered cert4_44 valid4_44 i hi
  · exact covered cert4_45 valid4_45 i hi
  · exact covered cert4_46 valid4_46 i hi
  · exact covered cert4_47 valid4_47 i hi
  · exact covered cert4_48 valid4_48 i hi
  · exact covered cert4_49 valid4_49 i hi
  · exact covered cert4_50 valid4_50 i hi
  · exact covered cert4_51 valid4_51 i hi
  · exact covered cert4_52 valid4_52 i hi
  · exact covered cert4_53 valid4_53 i hi
  · exact covered cert4_54 valid4_54 i hi
  · exact covered cert4_55 valid4_55 i hi
  · exact covered cert4_56 valid4_56 i hi
  · exact covered cert4_57 valid4_57 i hi
  · exact covered cert4_58 valid4_58 i hi
  · exact covered cert4_59 valid4_59 i hi
  · exact covered cert4_60 valid4_60 i hi
  · exact covered cert4_61 valid4_61 i hi
  · exact covered cert4_62 valid4_62 i hi
  · exact covered cert4_63 valid4_63 i hi
  · exact covered cert4_64 valid4_64 i hi
  · exact covered cert4_65 valid4_65 i hi
  · exact covered cert4_66 valid4_66 i hi
  · exact covered cert4_67 valid4_67 i hi
  · exact covered cert4_68 valid4_68 i hi
  · exact covered cert4_69 valid4_69 i hi
  · exact covered cert4_70 valid4_70 i hi
  · exact covered cert4_71 valid4_71 i hi

theorem hasCode4 (i : Nat) (hi : i < 43200) :
    Exists fun c => checkPattern 4 i c = true := by
  let b : Fin 72 := ⟨i / 600, by omega⟩
  have rem : i % 600 < 600 := Nat.mod_lt _ (by decide)
  have split : b.val * 600 + i % 600 = i := by dsimp [b]; omega
  simpa only [split] using (blocks4 b (i % 600) rem)

end OuterNumeric

namespace OuterIndex
open OuterNumeric

def digit (g : OuterSymbolic.Gate) : Nat :=
  g.left * (g.left + 1) + 2 * g.right + (if g.isOr then 1 else 0)

def asCode (g : OuterSymbolic.Gate) : GateCode := (g.isOr, g.left, g.right)

def keyLimit (m : Nat) : Nat := [6, 72, 1440, 43200].getD (m - 1) 0

theorem gateAt_digit (g : OuterSymbolic.Gate) (hl : g.left < 5) (hr : g.right ≤ g.left) :
    gateAt (digit g) = asCode g := by
  obtain ⟨d,l,r⟩ := g
  change l < 5 at hl
  change r ≤ l at hr
  cases d <;> interval_cases l <;> interval_cases r <;> decide

theorem digit_bound (g : OuterSymbolic.Gate) (j : Nat) (hj : j < 4) (h : g.legalAt j) :
    digit g < radix j := by
  obtain ⟨d,l,r⟩ := g
  obtain ⟨hl,hr⟩ := h
  change l < j + 2 at hl
  change r ≤ l at hr
  interval_cases j <;> interval_cases l <;> interval_cases r <;> cases d <;> decide

def DigitsLegal : Nat → List Nat → Prop
  | _, [] => True
  | j, a :: tail => a < radix j ∧ DigitsLegal (j + 1) tail

private theorem code_digits (gs : List OuterSymbolic.Gate) (j : Nat)
    (h : OuterSymbolic.LegalFrom j gs) (hl : j + gs.length ≤ 4) :
    DigitsLegal j (gs.map digit) ∧ (gs.map digit).map gateAt = gs.map asCode := by
  induction gs generalizing j with
  | nil => exact ⟨True.intro,rfl⟩
  | cons g gs ih =>
      obtain ⟨hg, hrest⟩ := h
      have hj : j < 4 := by simp only [List.length_cons] at hl; omega
      have ht : j + 1 + gs.length ≤ 4 := by simp only [List.length_cons] at hl; omega
      obtain ⟨hds, hmap⟩ := ih (j+1) hrest ht
      refine ⟨⟨digit_bound g j hj hg, hds⟩, ?_⟩
      obtain ⟨hleft, hright⟩ := hg
      simp only [List.map_cons, gateAt_digit g (by omega) hright, hmap]

def readDigits (m key : Nat) : List Nat :=
  (List.range m).map fun j => key / place m j % radix j

private theorem digits_one (a : Nat) (ha : a < 6) :
    ∃ key < keyLimit 1, readDigits 1 key = [a] := by
  refine ⟨a, ha, ?_⟩
  change [a / 1 % 6] = [a]
  simp [Nat.mod_eq_of_lt ha]

private theorem digits_two (a b : Nat) (ha : a < 6) (hb : b < 12) :
    ∃ key < keyLimit 2, readDigits 2 key = [a,b] := by
  let k := a * 12 + b
  have h0 : k / 12 % 6 = a := by dsimp [k]; omega
  have h1 : k % 12 = b := by dsimp [k]; omega
  refine ⟨k, ?_, ?_⟩
  · change k < 72
    dsimp [k]; omega
  · change [k / 12 % 6, k / 1 % 12] = [a,b]
    simp only [Nat.div_one, h0, h1]

private theorem digits_three (a b c : Nat) (ha : a < 6) (hb : b < 12) (hc : c < 20) :
    ∃ key < keyLimit 3, readDigits 3 key = [a,b,c] := by
  let k := a * 240 + b * 20 + c
  have h0 : k / 240 % 6 = a := by dsimp [k]; omega
  have h1 : k / 20 % 12 = b := by dsimp [k]; omega
  have h2 : k % 20 = c := by dsimp [k]; omega
  refine ⟨k, ?_, ?_⟩
  · change k < 1440
    dsimp [k]; omega
  · change [k / 240 % 6, k / 20 % 12, k / 1 % 20] = [a,b,c]
    simp only [Nat.div_one, h0, h1, h2]

private theorem digits_four (a b c d : Nat) (ha : a < 6) (hb : b < 12) (hc : c < 20) (hd : d < 30) :
    ∃ key < keyLimit 4, readDigits 4 key = [a,b,c,d] := by
  let k := a * 7200 + b * 600 + c * 30 + d
  have h0 : k / 7200 % 6 = a := by dsimp [k]; omega
  have h1 : k / 600 % 12 = b := by dsimp [k]; omega
  have h2 : k / 30 % 20 = c := by dsimp [k]; omega
  have h3 : k % 30 = d := by dsimp [k]; omega
  refine ⟨k, ?_, ?_⟩
  · change k < 43200
    dsimp [k]; omega
  · change [k / 7200 % 6, k / 600 % 12, k / 30 % 20, k / 1 % 30] = [a,b,c,d]
    simp only [Nat.div_one, h0, h1, h2, h3]

private theorem encode_digits (xs : List Nat) (h : DigitsLegal 0 xs) (hpos : 1 ≤ xs.length)
    (hmax : xs.length ≤ 4) : ∃ key < keyLimit xs.length, readDigits xs.length key = xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
  · simp at hpos
  · exact digits_one a h.1
  · exact digits_two a b h.1 h.2.1
  · exact digits_three a b c h.1 h.2.1 h.2.2.1
  · exact digits_four a b c d h.1 h.2.1 h.2.2.1 h.2.2.2.1
  · simp only [List.length_cons] at hmax
    omega

theorem encode_legal (gs : List OuterSymbolic.Gate) (h : OuterSymbolic.Legal gs)
    (hpos : 1 ≤ gs.length) (hmax : gs.length ≤ 4) :
    ∃ key < keyLimit gs.length, decode gs.length key = gs.map (fun g => (g.isOr, g.left, g.right)) := by
  obtain ⟨bounds, hgate⟩ := code_digits gs 0 h (by simpa using hmax)
  obtain ⟨key, hk, hcode⟩ := encode_digits (gs.map digit) bounds (by simpa using hpos) (by simpa using hmax)
  simp only [List.length_map] at hk hcode
  refine ⟨key, hk, ?_⟩
  change decode gs.length key = gs.map asCode
  calc
    _ = (readDigits gs.length key).map gateAt := by simp [decode, readDigits, List.map_map]
    _ = (gs.map digit).map gateAt := by rw [hcode]
    _ = gs.map asCode := hgate

end OuterIndex

open scoped BigOperators

namespace OuterInterpret
open OuterSymbolic

def asCode (g : Gate) : OuterNumeric.GateCode := (g.isOr, g.left, g.right)

private theorem numericRun (gs : List Gate) (j : Nat) (w : List Nat) :
    OuterNumeric.evalFrom j w (gs.map asCode) =
      (runFrom 0 OuterNumeric.orAnd OuterNumeric.literal j w gs).getLastD 0 := by
  induction gs generalizing j w with
  | nil => rfl
  | cons g gs ih => exact ih (j+1) _

theorem numericEval (gs : List Gate) (x : Nat) :
    OuterNumeric.shapeValue (gs.map asCode) x =
      eval 0 x OuterNumeric.orAnd OuterNumeric.literal gs :=
  numericRun gs 0 [x,0]

private theorem mapGetD {α β : Type} (f : α → β) (w : List α) (i : Nat) (z : α) :
    (w.map f).getD i (f z) = f (w.getD i z) := by
  induction w generalizing i with
  | nil => simp
  | cons a w ih => cases i <;> simp only [List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ih]

private theorem mapRun {α β : Type} (f : α → β) (z : α)
    (op : Bool → α → α → α) (op' : Bool → β → β → β)
    (fop : ∀ o a b, f (op o a b) = op' o (f a) (f b))
    (atoms : Nat → α) (gs : List Gate) (j : Nat) (w : List α) :
    (runFrom z op atoms j w gs).map f =
      runFrom (f z) op' (f ∘ atoms) j (w.map f) gs := by
  induction gs generalizing j w with
  | nil => rfl
  | cons g gs ih =>
      simp only [runFrom, ih, List.map_append, List.map_cons, List.map_nil]
      have harmon : ∀ s k,
          f (readSource z atoms w j s k) =
            readSource (f z) (f ∘ atoms) (w.map f) j s k := by
        intro s k
        by_cases hk : k = 1 <;> simp [readSource, hk, mapGetD]
      rw [gateValue, fop, harmon, harmon]
      rfl

theorem eval_map {α β : Type} (f : α → β) (z x : α)
    (op : Bool → α → α → α) (op' : Bool → β → β → β)
    (fop : ∀ o a b, f (op o a b) = op' o (f a) (f b))
    (atoms : Nat → α) (gs : List Gate) :
    f (eval z x op atoms gs) = eval (f z) (f x) op' (f ∘ atoms) gs := by
  unfold eval
  rw [← List.getLastD_map (f := f) (a := z), mapRun f z op op' fop]
  rfl

private theorem atomBoundRun {α : Type} (z : α) (op : Bool → α → α → α)
    (atoms atoms' : Nat → α) (e : ∀ i < 8, atoms i = atoms' i)
    (gs : List Gate) (j : Nat) (w : List α) (cap : j + gs.length ≤ 4) :
    runFrom z op atoms j w gs = runFrom z op atoms' j w gs := by
  induction gs generalizing j w with
  | nil => rfl
  | cons g gs ih =>
      have next : j + 1 + gs.length ≤ 4 := by
        simp only [List.length_cons] at cap
        omega
      have v : gateValue z op atoms w j g = gateValue z op atoms' w j g := by
        have l := e (2*j) (by omega)
        have r := e (2*j+1) (by omega)
        simp [gateValue, readSource, l, r]
      simp only [runFrom, v]
      exact ih (j+1) _ next

theorem eval_atoms {α : Type} (z x : α) (op : Bool → α → α → α)
    (atoms atoms' : Nat → α) (e : ∀ i < 8, atoms i = atoms' i)
    (gs : List Gate) (cap : gs.length ≤ 4) :
    eval z x op atoms gs = eval z x op atoms' gs := by
  unfold eval
  rw [atomBoundRun z op atoms atoms' e gs 0 _ (by simpa using cap)]

def boolOp (o a b : Bool) : Bool := if o then a || b else a && b

theorem natHomo (i : Nat) (o : Bool) (a b : Nat) :
    (OuterNumeric.orAnd o a b).testBit i = boolOp o (a.testBit i) (b.testBit i) := by
  cases o <;> simp [OuterNumeric.orAnd, boolOp, Nat.testBit_and, Nat.testBit_or]

def key (assign : Fin 8 → Bool) : Nat := ∑ i : Fin 8, if assign i then 2 ^ i.val else 0

theorem key_bound : ∀ f : Fin 8 → Bool, key f < 256 := by decide +kernel

theorem literal_bit : ∀ (f : Fin 8 → Bool) (i : Fin 8),
    (OuterNumeric.literal i.val).testBit (key f) = f i := by decide +kernel

theorem allMask_bit (f : Fin 8 → Bool) : OuterNumeric.allMask.testBit (key f) = true := by
  change (2^256 - 1 : Nat).testBit (key f) = true
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (key_bound f)

theorem allWord_bit (r : Nat) (hr : r < 32) :
    (BitVec.allOnes 32).getLsbD r = true := by
  rw [BitVec.getLsbD_allOnes]
  exact decide_eq_true hr

def sideBit (e : Bool) (r : Nat) (v : TwoOutputStructural.Pair) : Bool :=
  (if e then v.2 else v.1).getLsbD r

theorem pairHomo (e : Bool) (r : Nat) (o : Bool) (a b : TwoOutputStructural.Pair) :
    sideBit e r (TwoOutputStructural.combine o a b) =
      boolOp o (sideBit e r a) (sideBit e r b) := by
  cases e <;> cases o <;> simp [sideBit, TwoOutputStructural.combine, boolOp]

theorem shape_bit (gs : List Gate) (cap : gs.length ≤ 4)
    (atoms : Nat → TwoOutputStructural.Pair) (constant : ∀ i, (atoms i).1 = (atoms i).2)
    (e : Bool) (r : Nat) (hr : r < 32) :
    (OuterNumeric.shapeValue (gs.map asCode) (if e then OuterNumeric.allMask else 0)).testBit
      (key (fun i => (atoms i.val).1.getLsbD r)) =
    sideBit e r (eval (TwoOutputStructural.independent 0) TwoOutputStructural.varying
      TwoOutputStructural.combine atoms gs) := by
  let a : Fin 8 → Bool := fun i => (atoms i.val).1.getLsbD r
  change (OuterNumeric.shapeValue _ _).testBit (key a) = _
  rw [numericEval,
    eval_map (fun v : Nat => v.testBit (key a)) 0 _ OuterNumeric.orAnd boolOp (natHomo (key a)),
    eval_map (sideBit e r) (TwoOutputStructural.independent 0) _ TwoOutputStructural.combine boolOp
      (pairHomo e r)]
  have hz : sideBit e r (TwoOutputStructural.independent 0) = false := by
    cases e <;> simp [sideBit, TwoOutputStructural.independent]
  have hv : sideBit e r TwoOutputStructural.varying = e := by
    cases e
    · simp [sideBit, TwoOutputStructural.varying]
    · exact allWord_bit r hr
  have hx : (if e then OuterNumeric.allMask else 0).testBit (key a) = e := by
    cases e
    · exact Nat.zero_testBit _
    · exact allMask_bit a
  rw [hz, hv, hx, Nat.zero_testBit]
  apply eval_atoms _ _ _ _ _ ?_ _ cap
  intro i hi
  have h := literal_bit a ⟨i,hi⟩
  change (OuterNumeric.literal i).testBit (key a) = sideBit e r (atoms i)
  cases e
  · exact h
  · simpa [a, sideBit, constant i] using h

end OuterInterpret

namespace OuterRepair
open OuterNumeric OuterInterpret
open TwoOutputStructural

def atomWord (a : Nat → Pair) (i : Nat) : Sig :=
  if i = 0 then 0 else if i = 1 then BitVec.allOnes 32 else (a (i - 2)).1

private theorem evalCandidate_map {α β : Type} (f : α → β)
    (op : Bool → α → α → α) (op' : Bool → β → β → β)
    (h : ∀ d a b, f (op d a b) = op' d (f a) (f b)) (atom : Nat → α) (code : Nat) :
    f (evalCandidate op atom code) = evalCandidate op' (f ∘ atom) code := by
  by_cases h1 : code < 11
  · simp [evalCandidate, h1]
  by_cases h2 : code < 211 <;> simp [evalCandidate, evalOne, h1, h2, h]

private theorem evalCandidate_congr {α : Type} (op : Bool → α → α → α)
    (a b : Nat → α) (h : ∀ i < 10, a i = b i) (code : Nat) :
    evalCandidate op a code = evalCandidate op b code := by
  by_cases h1 : code < 11
  · simp only [evalCandidate, h1, ite_true]
    exact h _ (by omega)
  · have bound : ∀ k, k % 10 < 10 := fun k => Nat.mod_lt k (by decide)
    by_cases h2 : code < 211 <;> simp [evalCandidate, evalOne, h1, h2, h _ (bound _)]

private theorem wordHomo (r : Nat) (o : Bool) (a b : Sig) :
    (operate o a b).getLsbD r = boolOp o (a.getLsbD r) (b.getLsbD r) := by
  cases o <;> simp [operate, boolOp]

theorem candidate_bit (atoms : Nat → Pair) (r code : Nat) (hr : r < 32) :
    (evalCandidate orAnd atomic code).testBit (key (fun i => (atoms i.val).1.getLsbD r)) =
      (evalCandidate operate (atomWord atoms) code).getLsbD r := by
  let assign : Fin 8 → Bool := fun i => (atoms i.val).1.getLsbD r
  change (evalCandidate orAnd atomic code).testBit (key assign) = _
  rw [evalCandidate_map (fun v : Nat => v.testBit (key assign)) orAnd boolOp (natHomo _),
    evalCandidate_map (fun v : Sig => v.getLsbD r) operate boolOp (wordHomo _)]
  apply evalCandidate_congr
  intro i hi
  change (atomic i).testBit (key assign) = (atomWord atoms i).getLsbD r
  by_cases hz : i = 0
  · simp [atomic, atomWord, hz]
  by_cases ho : i = 1
  · simp only [atomic, atomWord, hz, ho, ite_false, ite_true]
    exact (allMask_bit assign).trans (allWord_bit r hr).symm
  · have same := literal_bit assign ⟨i-2, by omega⟩
    simpa [atomic, atomWord, hz, ho, assign] using same

def shapeLow (gs : List OuterSymbolic.Gate) : Nat := shapeValue (gs.map asCode) 0
def shapeHigh (gs : List OuterSymbolic.Gate) : Nat := shapeValue (gs.map asCode) allMask

theorem repair_of_check (gs : List OuterSymbolic.Gate) (cap : gs.length ≤ 4)
    (atoms : Nat → Pair) (constant : ∀ i, (atoms i).1 = (atoms i).2)
    (hit : OuterSymbolic.eval (independent 0) varying combine atoms gs = targets)
    (c : Nat) (valid : check gs.length (shapeLow gs) (shapeHigh gs) c = true) :
    0 < c ∧ candidateCost c + 2 ≤ gs.length ∧ evalCandidate operate (atomWord atoms) c ||| G = H := by
  let index (r : Nat) := key (fun i => (atoms i.val).1.getLsbD r)
  have lo : ∀ r < 32, (shapeLow gs).testBit (index r) = G.getLsbD r := by
    intro r hr
    simpa only [hit, Bool.false_eq_true, ite_false, shapeLow, index, sideBit, targets]
      using shape_bit gs cap atoms constant false r hr
  have hi : ∀ r < 32, (shapeHigh gs).testBit (index r) = H.getLsbD r := by
    intro r hr
    simpa only [hit, ite_true, shapeHigh, index, sideBit, targets]
      using shape_bit gs cap atoms constant true r hr
  have active : c ≠ 0 := by
    intro zero
    have cases0 : shapeLow gs = 0 ∨ shapeHigh gs = allMask ∨ shapeLow gs = shapeHigh gs := by
      simpa [check, zero, Bool.or_assoc] using valid
    rcases cases0 with e | e | e
    · apply (show G ≠ 0 by decide)
      apply BitVec.eq_of_getLsbD_eq
      intro r hr
      simpa [e] using (lo r hr).symm
    · apply (show H ≠ BitVec.allOnes 32 by decide)
      apply BitVec.eq_of_getLsbD_eq
      intro r hr
      have h := hi r hr
      rw [e] at h
      exact h.symm.trans ((allMask_bit _).trans (allWord_bit r hr).symm)
    · apply (show G ≠ H by decide)
      apply BitVec.eq_of_getLsbD_eq
      intro r hr
      have h := lo r hr
      rw [e] at h
      exact h.symm.trans (hi r hr)
  have step : candidateCost c + 2 ≤ gs.length ∧
      evalCandidate orAnd atomic c ||| shapeLow gs = shapeHigh gs := by
    simpa [check, active] using valid
  refine ⟨Nat.pos_of_ne_zero active, step.1, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  have same := congrArg (fun n : Nat => n.testBit (index r)) step.2
  simp only [Nat.testBit_or] at same
  rw [lo r hr, hi r hr] at same
  rw [BitVec.getLsbD_or, ← candidate_bit atoms r c hr]
  exact same

end OuterRepair

namespace OuterCandidate
open OuterNumeric TwoOutputStructural

theorem run_trans {k l : Nat} {bank middle out : List Sig}
    (first : Run k bank middle) (second : Run l middle out) : Run (k + l) bank out := by
  induction first with
  | done w => simpa only [Nat.zero_add] using second
  | @add n w middle v hv tail ih =>
      have h : n + 1 + l = n + l + 1 := by omega
      rw [h]
      exact Run.add hv (ih second)

theorem run_keeps {n : Nat} {bank out : List Sig} (h : Run n bank out) : bank ⊆ out := by
  induction h with
  | done w => exact fun _ hx => hx
  | @add n w out v hv tail ih => exact fun _ hx => ih (List.mem_cons_of_mem _ hx)


theorem operation_reachable (bank : List Sig) (o : Bool) {a b : Sig}
    (ha : a ∈ bank) (hb : b ∈ bank) :
    ∃ t ≤ 1, ∃ out, Run t bank out ∧ operate o a b ∈ out := by
  by_cases h : operate o a b ∈ bank
  · exact ⟨0, by omega, bank, Run.done _, h⟩
  · refine ⟨1, le_rfl, operate o a b :: bank, ?_, List.mem_cons_self⟩
    exact Run.add (op_choice o ha hb h) (Run.done _)

private theorem evalOne_reachable (bank : List Sig) (atom : Nat → Sig) (q : Nat)
    (atoms : ∀ i, atom i ∈ bank) :
    ∃ t ≤ 1, ∃ out, Run t bank out ∧ evalOne operate atom q ∈ out :=
  operation_reachable bank (q % 2 == 1) (atoms (q / 2 % 10)) (atoms (q / 20 % 10))

theorem candidate_reachable (bank : List Sig) (atom : Nat → Sig) (code : Nat)
    (_positive : 0 < code) (atoms : ∀ i, atom i ∈ bank) :
    ∃ t ≤ candidateCost code, ∃ out, Run t bank out ∧ evalCandidate operate atom code ∈ out := by
  by_cases small : code < 11
  · simp only [candidateCost, evalCandidate, small, ite_true]
    exact ⟨0, le_rfl, bank, Run.done _, atoms _⟩
  by_cases one : code < 211
  · simpa only [candidateCost, evalCandidate, small, ite_false, one, ite_true] using
      evalOne_reachable bank atom (code - 11) atoms
  let q := code - 211
  obtain ⟨k, hk, middle, first, hleft⟩ := evalOne_reachable bank atom (q / 20) atoms
  have hright := run_keeps first (atoms (q / 2 % 10))
  obtain ⟨l, hl, out, second, hval⟩ := operation_reachable middle (q % 2 == 1) hleft hright
  simp only [candidateCost, evalCandidate, small, one, ite_false]
  exact ⟨k + l, by omega, out, run_trans first second, hval⟩

end OuterCandidate

namespace Table98167Final

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open TwoOutputNormalization TwoOutputSplit TwoOutputMinimalCone

def NoSmallPairRun : Prop :=
  ∀ (k m : Nat) (bank : List TwoOutputStructural.Sig)
      (result : List TwoOutputStructural.Pair),
    k + m ≤ 8 → m ≤ 4 →
    TwoOutputStructural.Run k TwoOutputStructural.start bank →
    TwoOutputStructural.G ∈ bank →
    TwoOutputPairReplay.PairRun m
      (TwoOutputStructural.varying :: bank.map TwoOutputStructural.independent) result →
    TwoOutputStructural.targets ∈ result → False

private theorem available_mono {start larger order : List Nat} (hs : start ⊆ larger) :
    allAvailable start order ⊆ allAvailable larger order := by
  intro v hv
  unfold allAvailable at hv ⊢
  rcases List.mem_append.mp hv with h | h
  · exact List.mem_append.mpr (Or.inl h)
  · exact List.mem_append.mpr (Or.inr (hs h))

private theorem extend_inputs (order : List Nat) (avoid : Fin 6) :
    allAvailable base order ⊆ allAvailable (cleanBase avoid) order ++ [avoid.val] := by
  intro v hv
  change v ∈ order.reverse.map dest ++ base at hv
  rcases List.mem_append.mp hv with old | input
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl old)))
  · by_cases eq : v = avoid.val
    · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr eq))
    · have clean : v ∈ cleanBase avoid := by simp [cleanBase, input, eq]
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr clean)))


theorem countedSplit (p : List Gate4) (hp : p.length = 8) (a b : BitVec 4) (avoid : Fin 6)
    (S : Set (BitVec 4)) [DecidablePred (· ∈ S)]
    (hs : PackedCone p b (BitVec.ofNat 4 avoid.val) S) :
    ∃ core final : List (BitVec 64),
      TwoOutputSplit.Run (inside S).length ((cleanBase avoid).map initial) core ∧
      packedResult p b ∈ core ∧
      TwoOutputSplit.Run (outside S).length (core ++ [initial avoid.val]) final ∧
      packedResult p a ∈ final := by
  let coreIds := allAvailable (cleanBase avoid) (inside S)
  let endIds := allAvailable (coreIds ++ [avoid.val]) (outside S)
  have hin (j : Nat) (hj : j ∈ inside S) : j < 8 :=
    List.mem_range.mp (List.mem_of_mem_filter hj)
  have hout (j : Nat) (hj : j ∈ outside S) : j < 8 :=
    List.mem_range.mp (List.mem_of_mem_filter hj)
  have planIn := inside_plan p hp b avoid S hs
  have extend := extend_inputs (inside S) avoid
  have planOut := (outside_plan p S).weaken extend
  have runIn := replay_plan p hp planIn hin
  have runOut := replay_plan p hp planOut hout
  have cb : cleanBase avoid ⊆ base := fun _ h => List.mem_of_mem_filter h
  rw [initial_bank p hp _ (fun _ h => cb h)] at runIn
  have av : avoid.val ∈ base := List.mem_append.mpr (Or.inl (List.mem_range.mpr avoid.isLt))
  have coreMember : packedResult p b ∈ coreIds.map (signal p) := by
    have hid : b.toNat ∈ coreIds := cone_output_available p b avoid S hs
    have hv : signal p b.toNat ∈ coreIds.map (signal p) :=
      List.mem_map.mpr ⟨b.toNat,hid,rfl⟩
    simpa [signal] using hv
  have finalMember : packedResult p a ∈ endIds.map (signal p) := by
    have hid : a.toNat ∈ endIds :=
      available_mono (order := outside S) extend (output_available a S)
    have hv : signal p a.toNat ∈ endIds.map (signal p) :=
      List.mem_map.mpr ⟨a.toNat,hid,rfl⟩
    simpa [signal] using hv
  refine ⟨coreIds.map (signal p), endIds.map (signal p), runIn, coreMember, ?_, finalMember⟩
  simpa only [List.map_append, List.map_singleton, initial_signal p hp avoid.val av] using runOut

private theorem fBits : ∀ row : Fin 64,
    Nat.testBit 12144141665741348864
      (Finset.univ.sum fun j : Fin 6 => if row.val.testBit j.val = true then 2 ^ j.val else 0) =
        bit row (12144141665741348864 : BitVec 64) := by
  decide +kernel

private theorem gBits : ∀ row : Fin 64,
    Nat.testBit 12144141665741348864
      (Finset.univ.sum fun j : Fin 6 =>
        if row.val.testBit j.val = true ∧ j.val ≠ 2 then 2 ^ j.val else 0) =
        bit row CofactorInputs.output := by
  decide +kernel

theorem excludedOfPairTheory (theory : NoSmallPairRun) :
    ¬ (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ),
      PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧
      (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 12144141665741348864
        (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧
      o < 6 + C.size ∧
      (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 2) ∧
        (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧
      (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false =
        Nat.testBit 12144141665741348864
          (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 2 then 2 ^ j.val else 0))) := by
  classical
  rintro ⟨C, o, mono, size, hF, _hout, ⟨S, hm, hclosed⟩, hG⟩
  have hn : NativeCone C o 2 S := by
    refine ⟨hm, ?_, ?_⟩
    · intro h
      exact (hclosed 2 h).1 (by decide) rfl
    · intro j gate hj hwire i hi hprev
      have he : 6 + j - 6 = j := by omega
      exact (hclosed (6+j) hwire).2 (by omega) gate (by simp [he,hj]) i hi hprev
  let p := padded C
  let a := outputIndex C C.output
  let b := outputIndex C o
  have hp : p.length = 8 := padded_length C size
  have hPacked : PackedCone p b (BitVec.ofNat 4 (2 : Fin 6).val) (packedConeSet C S) :=
    preserve_cone C size o 2 (by decide) S hn
  have packedF : packedResult p a = (12144141665741348864 : BitVec 64) := by
    apply packed_matches C mono size C.output
    intro row
    exact (hF (fun i => row.val.testBit i.val)).trans (fBits row)
  have packedG : packedResult p b = CofactorInputs.output := by
    apply packed_matches C mono size o
    intro row
    exact (hG (fun i => row.val.testBit i.val)).trans (gBits row)
  let minCone := minimal p b
  have minimalPacked : PackedCone p b (BitVec.ofNat 4 (2 : Fin 6).val) minCone :=
    minimal_is_cone p hp b _ _ hPacked
  have insideCount : 4 ≤ (inside minCone).length :=
    TwoOutputConeCount.cofactor_cone_count p hp b (padded_reads_earlier C size)
      (packedConeSet C S) hPacked packedG
  have budget : (inside minCone).length + (outside minCone).length = 8 := budget_length minCone
  obtain ⟨core, final, runIn, cofactor, runOut, target⟩ := countedSplit p hp a b 2 minCone minimalPacked
  rw [packedG] at cofactor
  rw [packedF] at target
  obtain ⟨k, nk, bank, result, runCore, containsG, runPair, containsTargets⟩ :=
    TwoOutputPairReplay.both_replays runIn cofactor runOut target
  exact theory k (outside minCone).length bank result (by omega) (by omega)
    runCore containsG runPair containsTargets


end Table98167Final

namespace Table98167Exact
open OuterNumeric OuterRepair OuterCandidate TwoOutputStructural

private theorem findCode (n i : Nat) (lo : 1 ≤ n) (top : n ≤ 4)
    (bound : i < OuterIndex.keyLimit n) : ∃ c, checkPattern n i c = true := by
  interval_cases n
  · exact hasCode1 i (by simpa [OuterIndex.keyLimit] using bound)
  · exact hasCode2 i (by simpa [OuterIndex.keyLimit] using bound)
  · exact hasCode3 i (by simpa [OuterIndex.keyLimit] using bound)
  · exact hasCode4 i (by simpa [OuterIndex.keyLimit] using bound)

theorem noSmallPairRun : Table98167Final.NoSmallPairRun := by
  intro k m bank result budget outerBound core hasG exterior correct
  have zero : (0 : Sig) ∈ bank := run_keeps core (by simp [start])
  have one : BitVec.allOnes 32 ∈ bank := run_keeps core (by simp [start])
  obtain ⟨gs, leavesCount, ne, legal, atoms, atomIn, hit⟩ :=
    OuterSymbolic.extractPair zero exterior correct
  have cap : gs.length ≤ 4 := by omega
  have hp : 1 ≤ gs.length := by
    cases gs <;> simp_all
  obtain ⟨i, iBound, pattern⟩ := OuterIndex.encode_legal gs legal hp cap
  obtain ⟨code, checked⟩ := findCode _ i hp cap iBound
  have valid : check gs.length (shapeLow gs) (shapeHigh gs) code = true := by
    change decode gs.length i = gs.map OuterInterpret.asCode at pattern
    unfold checkPattern at checked
    rw [pattern] at checked
    exact checked
  have pairStable (i : Nat) : (atoms i).1 = (atoms i).2 := by
    obtain ⟨v, hv, e⟩ := List.mem_map.mp (atomIn i)
    rw [← e]
    rfl
  have atomAvailable (i : Nat) : atomWord atoms i ∈ bank := by
    by_cases hz : i = 0
    · simpa [atomWord, hz] using zero
    by_cases ho : i = 1
    · simpa [atomWord, hz, ho] using one
    · obtain ⟨v, hv, e⟩ := List.mem_map.mp (atomIn (i-2))
      simpa [atomWord, hz, ho, ← e, independent] using hv
  obtain ⟨positive, saved, completion⟩ := repair_of_check gs cap atoms pairStable hit code valid
  obtain ⟨n, count, final, extra, hvalue⟩ := candidate_reachable bank (atomWord atoms) code positive atomAvailable
  let v := evalCandidate operate (atomWord atoms) code
  have reach := run_trans core extra
  have gMember := run_keeps extra hasG
  have vMono := TwoOutputAbstractBounds.bank_monotone reach v hvalue
  have cannot := TwoOutputAbstractBounds.no_full_common_bank reach (by omega)
  rcases completionFromOr v vMono completion with h | h
  · exact cannot ⟨gMember, Or.inl (h ▸ hvalue)⟩
  · exact cannot ⟨gMember, Or.inr (h ▸ hvalue)⟩

theorem result : ¬ (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 12144141665741348864 (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧ o < 6 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 2) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = Nat.testBit 12144141665741348864 (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 2 then 2 ^ j.val else 0))) := by
  exact Table98167Final.excludedOfPairTheory noSmallPairRun

end Table98167Exact

end PEqualNP.Outside.L_meta_98167

theorem PEqualNP.Outside.L_meta_98167 : ¬ (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 12144141665741348864 (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧ o < 6 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 2) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = Nat.testBit 12144141665741348864 (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 2 then 2 ^ j.val else 0))) := by
  exact PEqualNP.Outside.L_meta_98167.Table98167Exact.result

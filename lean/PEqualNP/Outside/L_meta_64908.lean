import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64908

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [2, 16]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.and, [13, 19]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332102 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64908

theorem PEqualNP.Outside.L_meta_64908 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332102 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_64908.witness, PEqualNP.Outside.L_meta_64908.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64908.witness_represents⟩

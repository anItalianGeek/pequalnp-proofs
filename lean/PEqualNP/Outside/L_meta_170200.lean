import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170200_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.and, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_170200_aux

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_meta_170200 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (54044020174749824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_170200_aux.witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170200_aux.witness]

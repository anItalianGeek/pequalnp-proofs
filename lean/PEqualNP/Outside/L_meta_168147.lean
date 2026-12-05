import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168147_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [3, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_168147_aux

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_meta_168147 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (104853036621661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_168147_aux.witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168147_aux.witness]

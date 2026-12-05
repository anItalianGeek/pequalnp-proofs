import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168415_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [3, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168415_aux

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_meta_168415 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1095267976191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_168415_aux.witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168415_aux.witness]

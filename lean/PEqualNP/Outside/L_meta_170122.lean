import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170122_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [4, 3]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_170122_aux

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_meta_170122 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196953084392898560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_170122_aux.witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170122_aux.witness]

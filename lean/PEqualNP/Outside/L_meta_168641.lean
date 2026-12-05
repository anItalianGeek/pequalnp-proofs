import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168641_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [4, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [11, 1]⟩], 12⟩

end PEqualNP.Outside.L_meta_168641_aux

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_meta_168641 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13890227446009299012 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_168641_aux.witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168641_aux.witness]

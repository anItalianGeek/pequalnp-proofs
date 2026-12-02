import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_140

def bank (F : Type) [Field F] : Fin 6 → Fin 3 → F :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,0], ![1,0,1], ![0,1,1]]

def group : Fin 3 → Fin 6 → Option (Fin 3) :=
  ![![some 0, some 1, some 2, some 1, some 2, none],
    ![some 1, some 0, some 2, some 1, none, some 2],
    ![some 1, some 2, some 0, none, some 1, some 2]]

def coeff (F : Type) [Field F] : Fin 3 → Fin 6 → F :=
  ![![1,-1,-1,1,1,0], ![-1,1,-1,1,0,1], ![-1,-1,1,0,1,1]]

end PEqualNP.Outside.L_gct_140

theorem PEqualNP.Outside.L_gct_140 :
    ∀ (F : Type) [Field F], PEqualNP.RiffleRank.RiffleRankLe 6 (PEqualNP.RiffleRank.pairId (Fin 3) F) := by
  intro F _
  let A := PEqualNP.Outside.L_gct_140.bank F
  let R := PEqualNP.Outside.L_gct_140.group
  let E := PEqualNP.Outside.L_gct_140.coeff F
  refine ⟨fun i a b c d => A i a * (if R b i = some c then E b i else 0) *
    (if R b i = some d then 1 else 0), ?_, ?_⟩
  · intro i
    exact ⟨A i, fun b c => if R b i = some c then E b i else 0,
      fun b d => if R b i = some d then 1 else 0, fun _ _ _ _ => rfl⟩
  · intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [Fin.sum_univ_six, PEqualNP.RiffleRank.pairId, A, R, E,
        PEqualNP.Outside.L_gct_140.bank, PEqualNP.Outside.L_gct_140.group,
        PEqualNP.Outside.L_gct_140.coeff]

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_5909 :
    let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 11 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2211687263 : Nat) + (4264176764 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  dsimp only
  let cover : Finset (Fin 6 → Fin 3) := ([![2, 0, 0, 2, 2, 0],
    ![2, 2, 1, 1, 1, 1],
    ![1, 2, 2, 1, 0, 0],
    ![0, 2, 1, 0, 2, 0],
    ![1, 1, 1, 2, 1, 0],
    ![0, 2, 1, 0, 0, 2],
    ![1, 0, 1, 2, 2, 1],
    ![2, 1, 0, 1, 2, 1],
    ![1, 2, 0, 2, 1, 1],
    ![2, 1, 0, 0, 0, 2]] : List (Fin 6 → Fin 3)).toFinset
  refine ⟨cover, ?_, ?_⟩
  · decide +kernel +revert
  · decide +kernel +revert

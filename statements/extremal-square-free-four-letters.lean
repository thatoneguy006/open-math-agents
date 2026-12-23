import Mathlib.Data.List.Basic

/-!
# Extending square-free words over a four-letter alphabet

Source: https://arxiv.org/abs/2608.10591, Conjecture 1.2, four-letter case
Platform: https://lefttosolve.com/cs/p/extremal-square-free-four-letters
Credit: @thatoneguy006
-/

namespace OMA.S_extremal_square_free_four_letters

/-- No nonempty block appears twice in immediate succession. -/
def SquareFreeWord (w : List (Fin 4)) : Prop :=
  ¬ ∃ u x v : List (Fin 4), x ≠ [] ∧ w = u ++ x ++ x ++ v

/-- Splitting at either endpoint is allowed. -/
theorem main :
    ∀ w : List (Fin 4), SquareFreeWord w →
      ∃ (u v : List (Fin 4)) (a : Fin 4), w = u ++ v ∧ SquareFreeWord (u ++ [a] ++ v) := by
  sorry

end OMA.S_extremal_square_free_four_letters

import Mathlib.Data.List.Basic

/-!
# Are shuffle squares avoidable on four letters?

Source: https://hexagonmath.org/2612.01822
Credit: @thatoneguy006
Four-letter conjecture, also arXiv:2503.22043 Section 1.2
Platform: https://lefttosolve.com/cs/p/shuffle-squares-4-avoidable
-/

namespace OMA.S_shuffle_squares_4_avoidable

/-- Interleaving preserves the order within each of its two inputs. -/
inductive Mix : List (Fin 4) → List (Fin 4) → List (Fin 4) → Prop
  | nil : Mix [] [] []
  | left (a : Fin 4) {u v w} : Mix u v w → Mix (a :: u) v (a :: w)
  | right (a : Fin 4) {u v w} : Mix u v w → Mix u (a :: v) (a :: w)

theorem main :
    ∃ w : ℕ → Fin 4, ∀ i n : ℕ, ∀ u : List (Fin 4), u ≠ [] →
      ¬ Mix u u ((List.range n).map (fun j => w (i + j))) := by
  sorry

end OMA.S_shuffle_squares_4_avoidable

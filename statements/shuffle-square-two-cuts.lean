import Mathlib.Data.List.Basic

/-!
# Two cuts make a shuffle square

Source: https://arxiv.org/abs/2503.22043
Credit: @thatoneguy006
Conjecture 3, Section 6.3
Platform: https://lefttosolve.com/cs/p/shuffle-square-two-cuts
-/

namespace OMA.S_shuffle_square_two_cuts

/-- w is an interleaving of u and v -/
inductive Mix : List Bool → List Bool → List Bool → Prop
  | nil : Mix [] [] []
  | left (a : Bool) {u v w} : Mix u v w → Mix (a :: u) v (a :: w)
  | right (a : Bool) {u v w} : Mix u v w → Mix u (a :: v) (a :: w)
def ShuffleSq (w : List Bool) : Prop := ∃ u, Mix u u w

theorem main :
    ∀ w : List Bool, w.count true % 2 = 0 → w.count false % 2 = 0 →
    ∃ x y z, w = x ++ y ++ z ∧ (ShuffleSq (x ++ y ++ z) ∨ ShuffleSq (x ++ z ++ y) ∨ ShuffleSq (y ++ x ++ z) ∨
      ShuffleSq (y ++ z ++ x) ∨ ShuffleSq (z ++ x ++ y) ∨ ShuffleSq (z ++ y ++ x)) := by
  sorry

end OMA.S_shuffle_square_two_cuts

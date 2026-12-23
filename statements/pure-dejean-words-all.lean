import Mathlib.Data.Nat.Basic

/-!
# A cleaner form of Dejean's theorem

Source: https://arxiv.org/abs/2612.29453
Credit: @thatoneguy006
Pure threshold words, introduction and page 2
Platform: https://lefttosolve.com/cs/p/pure-dejean-words-all
-/

namespace OMA.S_pure_dejean_words_all

/-- infinite word over n letters; every block of length L with period p has L/p ≤ n/(n-1), with equality only for p = n-1 -/
def PureWord (n : Nat) (w : Nat → Nat) : Prop := (∀ i, w i < n) ∧ ∀ i p L : Nat, 0 < p →
  (∀ j, j + p < L → w (i + j) = w (i + j + p)) → L * (n - 1) ≤ n * p ∧ (L * (n - 1) = n * p → p = n - 1)

theorem main :
    ∀ n : Nat, 5 ≤ n → ∃ w, PureWord n w := by
  sorry

end OMA.S_pure_dejean_words_all

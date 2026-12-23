import Mathlib.Data.Real.Basic

/-!
# How little repetition is possible in a palindrome-rich word on five letters?

Source: https://arxiv.org/abs/2611.13676
Credit: @thatoneguy006
Conjecture 1.1, d = 5
Platform: https://lefttosolve.com/cs/p/rich-words-threshold-five
-/

namespace OMA.S_rich_words_threshold_five

def Pal (w : Nat → Nat) (i n : Nat) : Prop := ∀ j, j < n → w (i + j) = w (i + n - 1 - j)
/-- every block ends with a palindrome that occurs only once in it (= as many palindromes as possible) -/
def Rich (w : Nat → Nat) : Prop := ∀ i n, 0 < n → ∃ m, 0 < m ∧ m ≤ n ∧ Pal w (i + n - m) m ∧
  ∀ s, s + m < n → ∃ j, j < m ∧ w (i + s + j) ≠ w (i + n - m + j)
/-- a block of length L with period p always has L / p ≤ e -/
def ExpLe (w : Nat → Nat) (e : ℝ) : Prop :=
  ∀ i p L : Nat, 0 < p → (∀ j, j + p < L → w (i + j) = w (i + j + p)) →
    (L : ℝ) ≤ e * p

/-- Taking the infimum over finite upper bounds also covers words of
unbounded exponent, which supply no such bound. -/
theorem main :
    ∃ x : ℝ, 2 < x ∧ x < 3 ∧ x ^ 5 - 2 * x ^ 4 - 1 = 0 ∧
      IsGLB {e : ℝ | ∃ w : Nat → Nat, (∀ i, w i < 5) ∧ Rich w ∧ ExpLe w e}
        (1 + 1 / (3 - x)) := by
  sorry

end OMA.S_rich_words_threshold_five

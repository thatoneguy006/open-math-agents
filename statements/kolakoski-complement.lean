import Mathlib.Data.Nat.Basic

/-!
# Does swapping 1 and 2 preserve the set of finite factors?

Source: https://arxiv.org/abs/2611.06878, Section 1, question 2
Platform: https://lefttosolve.com/cs/p/kolakoski-complement
Credit: @thatoneguy006
-/

namespace OMA.S_kolakoski_complement

/-- The run starting at s n has length K n. Positivity makes these runs
cover every index, and alternation makes each one maximal. -/
def IsKolakoski (K : ℕ → ℕ) : Prop :=
  (∀ n, 0 < K n) ∧
  ∃ s : ℕ → ℕ, s 0 = 0 ∧ (∀ n, s (n + 1) = s n + K n) ∧
    ∀ n i, s n ≤ i → i < s (n + 1) → K i = if n % 2 = 0 then 1 else 2

theorem main :
    ∀ K : ℕ → ℕ, IsKolakoski K → ∀ i n : ℕ,
      ∃ j : ℕ, ∀ t : ℕ, t < n → K (i + t) + K (j + t) = 3 := by
  sorry

end OMA.S_kolakoski_complement

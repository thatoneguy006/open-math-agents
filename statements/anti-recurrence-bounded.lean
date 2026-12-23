import Mathlib.Data.Nat.Basic

/-!
# Anti-recurrence numbers: always close to a straight line?

Source: https://arxiv.org/abs/2506.13337
Credit: @thatoneguy006
Weak form following Conjecture 4, with equation (3)
Platform: https://lefttosolve.com/cs/p/anti-recurrence-bounded
-/

namespace OMA.S_anti_recurrence_bounded

def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sum n f + f n
/-- A k n = n-th anti-recurrence number, B j = j-th positive number that is not one (j from 1) -/
def IsAnti (k : Nat) (c : Nat → Nat) (A B : Nat → Nat) : Prop :=
  A 0 = 0 ∧ (∀ n, A n < A (n+1)) ∧ (∀ j, B j < B (j+1)) ∧ B 0 = 0 ∧
  (∀ x, 0 < x → ((∃ n, 0 < n ∧ A n = x) ↔ ¬ ∃ j, 0 < j ∧ B j = x)) ∧
  ∀ n, A (n+1) = sum k (fun i => c i * B (n * k + i + 1))

theorem main :
    ∀ (k : Nat) (c : Nat → Nat), 2 ≤ k → (∀ i, i < k → 0 < c i) →
    ∀ A B, IsAnti k c A B → ∃ C, ∀ n, A n ≤ (k * sum k c + 1) * n + C ∧ (k * sum k c + 1) * n ≤ A n + C := by
  sorry

end OMA.S_anti_recurrence_bounded

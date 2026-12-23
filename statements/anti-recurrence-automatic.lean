import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

/-!
# Clergyman's conjecture: anti-recurrence numbers come from an automaton

Source: https://arxiv.org/abs/2506.13337
Credit: @thatoneguy006

Conjecture 4, with the complementary sequences of equation (3).
Platform: https://lefttosolve.com/cs/p/anti-recurrence-automatic
-/

namespace OMA.S_anti_recurrence_automatic

def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sum n f + f n
/-- A n = n-th anti-recurrence number, B j = j-th positive number that is not one (j from 1) -/
def IsAnti (k : Nat) (c : Nat → Nat) (A B : Nat → Nat) : Prop :=
  A 0 = 0 ∧ (∀ n, A n < A (n+1)) ∧ (∀ j, B j < B (j+1)) ∧ B 0 = 0 ∧
  (∀ x, 0 < x → ((∃ n, 0 < n ∧ A n = x) ↔ ¬ ∃ j, 0 < j ∧ B j = x)) ∧
  ∀ n, A (n+1) = sum k (fun i => c i * B (n * k + i + 1))

/-- A finite automaton with output, reading most significant digit first.
The empty input represents zero, and leading zeros are permitted. -/
def Automatic (t : ℕ) (u : ℕ → ℤ) : Prop :=
  ∃ (N : ℕ) (start : Fin N) (step : Fin N → Fin t → Fin N) (out : Fin N → ℤ),
    ∀ w : List (Fin t), out (w.foldl step start) =
      u (w.foldl (fun n d => t * n + d.val) 0)

theorem main :
    ∀ (k : ℕ) (c : ℕ → ℕ), 2 ≤ k → (∀ i < k, 0 < c i) →
    ∀ A B, IsAnti k c A B →
      Automatic (sum k c) (fun n => (A n : ℤ) - ↑((k * sum k c + 1) * n)) := by
  sorry

end OMA.S_anti_recurrence_automatic

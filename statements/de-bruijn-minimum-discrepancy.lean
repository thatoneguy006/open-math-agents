import Mathlib.Data.Nat.Basic

/-!
# The most balanced de Bruijn sequences

Source: https://arxiv.org/abs/2407.17367
Credit: @thatoneguy006
Conjecture 1
Platform: https://lefttosolve.com/cs/p/de-bruijn-minimum-discrepancy
-/

namespace OMA.S_de_bruijn_minimum_discrepancy

/-- Periodicity gives circular windows. Distinct windows exhaust all k^n words.
The constant windows force discrepancy at least n. -/
def occ (w : Nat → Nat) (a s : Nat) : Nat → Nat
  | 0 => 0
  | L+1 => occ w a s L + (if w (s + L) = a then 1 else 0)
def DeBruijn (n k : Nat) (w : Nat → Nat) : Prop := (∀ i, w i < k) ∧ (∀ i, w (i + k^n) = w i) ∧
  ∀ i j, i < k^n → j < k^n → (∀ t, t < n → w (i + t) = w (j + t)) → i = j

theorem main :
    ∀ n k : Nat, 1 ≤ n → 2 ≤ k → (n, k) ≠ (2, 3) → (n, k) ≠ (2, 4) →
    ∃ w, DeBruijn n k w ∧ ∀ s L a b, L ≤ k^n → a < k → b < k → occ w a s L ≤ occ w b s L + n := by
  sorry

end OMA.S_de_bruijn_minimum_discrepancy

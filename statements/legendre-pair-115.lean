import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic

/-!
# Binary Legendre pair of length 115 (smallest open length)

Source: https://arxiv.org/abs/2611.31067
Credit: @thatoneguy006
Equation (1) and the open length on page 2
Platform: https://lefttosolve.com/cs/p/legendre-pair-115
-/

namespace OMA.S_legendre_pair_115

def paf {n : ℕ} [NeZero n] (a : Fin n → ℤ) (s : ℕ) : ℤ :=
  ∑ i : Fin n, a i * a ⟨(i.val + s) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
def IsLegendrePair {n : ℕ} [NeZero n] (a b : Fin n → ℤ) : Prop :=
  (∀ i, a i = 1 ∨ a i = -1) ∧ (∀ i, b i = 1 ∨ b i = -1) ∧
  ∀ s, 1 ≤ s → s ≤ n / 2 → paf a s + paf b s = -2

theorem main :
    ∃ a b : Fin 115 → ℤ, IsLegendrePair a b := by
  sorry

end OMA.S_legendre_pair_115

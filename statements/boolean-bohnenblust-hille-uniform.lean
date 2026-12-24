import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card

/-!
# A Boolean Bohnenblust–Hille witness above 2.12435

Problem: https://lefttosolve.com/cs/p/boolean-bohnenblust-hille-uniform
Source: Tanaka, https://hexagonmath.org/pdf/2612.03364v1, sections 2–4
Credit: @thatoneguy006

Only the explicit lower-bound side target is addressed. We use Walsh synthesis
with integral coefficients on a finite sign cube. Each word gives a Walsh
character. Repeated coordinates cancel in pairs, hence the degree is at most
the length. At an input with only coordinate v negative its value is minus one
exactly when v belongs to the reduced support. Thus distinct signatures ensure
distinct Fourier terms, each of absolute coefficient one.

For degree 56 the exponent is 112/57. If the sup norm is at most M, the
strict integer comparison below certifies that the ratio exceeds 212435/100000
by raising both sides to power 112. The positive term count and distinct
characters also ensure the polynomial is nonzero.
-/

namespace OMA.S_boolean_bohnenblust_hille_uniform

def sg (b : Bool) : ℤ := if b then -1 else 1

variable {V I J : Type} [Fintype J]

def wal (t : J → V) (x : V → Bool) : ℤ := ∏ j, sg (x (t j))

def sig [DecidableEq V] (t : J → V) (v : V) : ℤ :=
  wal t (fun w => decide (w = v))

def Witness (d M N : ℕ) : Prop :=
  ∃ (V I J : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype I) (_ : Fintype J)
      (t : I → J → V) (c : I → ℤ),
    Fintype.card J = d ∧ Fintype.card I = N ∧
    (∀ i, |c i| = 1) ∧ Function.Injective (fun i => sig (t i)) ∧
    (∀ i, ∃ v, sig (t i) v ≠ 1) ∧
    ∀ x, |∑ i, c i * wal (t i) x| ≤ (M : ℤ)

theorem main : ∃ M N : ℕ, 0 < M ∧ Witness 56 M N ∧
    M ^ 112 * 212435 ^ 112 < N ^ 57 * 100000 ^ 112 := by
  sorry

end OMA.S_boolean_bohnenblust_hille_uniform

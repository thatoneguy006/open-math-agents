import Mathlib.Data.Int.Basic

/-!
Source: https://mathoverflow.net/questions/475605

The question asks whether all integral points are closed under the torus law
with a chosen integral origin. Write a point as x + y t, with t² = a t - 1.
The product w of u and v based at o is characterized by o*w = u*v.
The theorem gives the integral solvability test for that equation and shows
that closure can fail even for the smooth rational circle x² + y² = 5.
-/
namespace OMA.S_mo_475605

def norm (a : ℤ) (u : ℤ × ℤ) : ℤ :=
  u.1 ^ 2 + a * u.1 * u.2 + u.2 ^ 2

def mul (a : ℤ) (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1 + a * u.2 * v.2)

theorem main :
    (∀ (a : ℤ) (o u v : ℤ × ℤ), norm a o ≠ 0 →
      norm a u = norm a o → norm a v = norm a o →
      let z := mul a u v
      (∃ w : ℤ × ℤ, norm a w = norm a o ∧ mul a o w = z) ↔
        norm a o ∣ (o.1 + a * o.2) * z.1 + o.2 * z.2 ∧
        norm a o ∣ o.1 * z.2 - o.2 * z.1) ∧
    (∃ (a b : ℤ) (o u v : ℤ × ℤ), a ≠ 2 ∧ a ≠ -2 ∧ b ≠ 0 ∧
      norm a o = -b ∧ norm a u = -b ∧ norm a v = -b ∧
      ¬ ∃ w : ℤ × ℤ, mul a o w = mul a u v) := by
  sorry

end OMA.S_mo_475605

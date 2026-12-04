import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-!
Source: https://mathoverflow.net/questions/326148

Quantitative promises from total variation for uniform words. Take p(g) to
be the fraction of words ending at g, sampling either exact-length words or a
specified collection of shorter words uniformly. The reference count is the
size of that collection times the uniform mass u. The two standard formulas
for total variation are half the total absolute deviation and the total
deficit. The second estimate spells out which underrepresentation threshold
is forced by a given distance from uniformity.
-/
namespace OMA.S_mo_326148
open Finset

theorem main : ∀ (G : Type) [Fintype G] [DecidableEq G] (p : G → ℝ) (u t : ℝ),
    (∀ g, 0 ≤ p g) → (∑ g, p g) = 1 → (Fintype.card G : ℝ) * u = 1 →
    0 ≤ t → t ≤ 1 →
    let bad := univ.filter (fun g => t*u ≤ |p g-u|)
    let low := univ.filter (fun g => p g < (1-t)*u)
    ((bad.card : ℝ) * t*u ≤ ∑ g, |p g-u|) ∧
    ((∑ g, max (u-p g) 0) ≤ t + (low.card : ℝ) * ((1-t)*u)) := by
  sorry
end OMA.S_mo_326148

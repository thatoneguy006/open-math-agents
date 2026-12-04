import OMAStatements.S_mo_475605
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_475605

private theorem norm_mul (a : ℤ) (u v : ℤ × ℤ) :
    norm a (mul a u v) = norm a u * norm a v := by
  simp only [norm, mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_475605.main := by
  constructor
  · intro a o u v hd hu hv
    dsimp only
    let z := mul a u v
    change (∃ w, norm a w = norm a o ∧ mul a o w = z) ↔ _
    constructor
    · rintro ⟨w, _, he⟩
      change (_ ∣ (o.1 + a * o.2) * z.1 + o.2 * z.2) ∧ (_ ∣ o.1 * z.2 - o.2 * z.1)
      rw [← he]
      exact ⟨⟨w.1, by simp only [norm, mul]; ring⟩, ⟨w.2, by simp only [norm, mul]; ring⟩⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      change (o.1 + a * o.2) * z.1 + o.2 * z.2 = norm a o * x at hx
      change o.1 * z.2 - o.2 * z.1 = norm a o * y at hy
      have he : mul a o (x,y) = z := by
        apply Prod.ext
        · apply mul_left_cancel₀ hd
          simp only [norm, mul] at hx hy ⊢
          linear_combination -o.1 * hx + o.2 * hy
        · apply mul_left_cancel₀ hd
          simp only [norm, mul] at hx hy ⊢
          linear_combination -o.2 * hx - (o.1+a*o.2) * hy
      refine ⟨(x,y), ?_, he⟩
      apply mul_left_cancel₀ hd
      rw [← norm_mul, he]
      change norm a (mul a u v) = _
      rw [norm_mul, hu, hv]
  · refine ⟨0, -5, (1,2), (1,-2), (1,-2), by decide, by decide, by decide,
      by decide, by decide, by decide, ?_⟩
    rintro ⟨⟨x,y⟩, he⟩
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    norm_num [mul] at hx hy
    omega


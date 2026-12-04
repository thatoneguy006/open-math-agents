import OMAStatements.S_mo_326148
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_326148.main := by
  intro G _ _ p u t hp _ hcard ht ht'
  classical
  dsimp only
  have hu : 0 ≤ u := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (Fintype.card G) : (0:ℝ) ≤ _) hn.le
    linarith
  constructor
  · calc
      _ = ∑ g ∈ univ.filter (fun g => t*u ≤ |p g-u|), t*u := by simp; ring
      _ ≤ ∑ g ∈ univ.filter (fun g => t*u ≤ |p g-u|), |p g-u| :=
        sum_le_sum fun g hg => (mem_filter.mp hg).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun g _ _ => abs_nonneg _)
  · calc
      _ ≤ ∑ g : G, (t*u + if p g < (1-t)*u then (1-t)*u else 0) := by
        apply sum_le_sum
        intro g _
        split_ifs with h
        · apply max_le <;> nlinarith [hp g]
        · apply max_le
          · linarith
          · positivity
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp only [sum_const, card_univ, nsmul_eq_mul]
        linear_combination t * hcard


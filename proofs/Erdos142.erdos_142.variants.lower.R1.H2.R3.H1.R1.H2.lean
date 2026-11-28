import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1
-- Credit: @thatoneguy006

/-!
Bertrand gives a prime 2N < p <= 4N. An extremal progression-free S in [1, N] maps
injectively into ZMod p. A progression with nonzero step in the image lifts to an integer
progression in S, since consecutive lifts differ by integers of size below N that agree
modulo p > 2N; this contradicts the freeness of S.
-/

namespace OMAStepR3H1R1H2

open Erdos142

/-- Restated from the merged reduction `Erdos142.erdos_142.variants.lower.R2`. -/
lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

/-- Restated from the merged reduction `Erdos142.erdos_142.variants.lower.R2`. -/
lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  let c : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprogression
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprogression)).elim
  have hbound : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩

theorem step : ∀ k N : ℕ, 4 ≤ k → 2 ≤ N →
    ∃ (p : ℕ) (_ : p.Prime) (A : Finset (ZMod p)), 2*N < p ∧ p ≤ 4*N ∧
      r k N = A.card ∧ ∀ a d : ZMod p, (∀ i : Fin k, a+(i.val : ZMod p)*d ∈ A) → d=0 := by
  classical
  intro k N hk hN
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  obtain ⟨S, hS, hfree, hcard⟩ := extremizer (k := k) (by omega) N
  have hSb : ∀ x ∈ S, 1 ≤ x ∧ x ≤ N := fun x hx => Finset.mem_Icc.mp (hS hx)
  refine ⟨p, hp, S.image (fun x : ℕ => (x : ZMod p)), hlt, by omega, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, hcard]
    intro x hx y hy hxy
    have h1 := hSb x hx
    have h2 := hSb y hy
    have := (ZMod.natCast_eq_natCast_iff' x y p).1 hxy
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · intro a d h
    by_contra hd
    have hmem : ∀ i : Fin k, ∃ x ∈ S, (x : ZMod p) = a + (i.val : ZMod p) * d :=
      fun i => Finset.mem_image.mp (h i)
    choose x hxS hx using hmem
    let y : ℕ → ℕ := fun i => if hi : i < k then x ⟨i, hi⟩ else 0
    have hyS : ∀ i < k, y i ∈ S := fun i hi => by simp only [y, dif_pos hi]; exact hxS _
    have hyb : ∀ i < k, 1 ≤ y i ∧ y i ≤ N := fun i hi => hSb _ (hyS i hi)
    have hyx : ∀ i < k, (y i : ZMod p) = a + (i : ZMod p) * d := fun i hi => by
      simp only [y, dif_pos hi]; exact hx _
    have h0 := hyb 0 (by omega)
    have h1 := hyb 1 (by omega)
    set e : ℤ := (y 1 : ℤ) - y 0 with he
    -- consecutive lifts differ by exactly e
    have hcons : ∀ i, i + 1 < k → ((y (i + 1) : ℤ) - y i) = e := by
      intro i hi
      have hb1 := hyb (i + 1) hi
      have hb0 := hyb i (by omega)
      have hz : (((y (i + 1) : ℤ) - y i - e : ℤ) : ZMod p) = 0 := by
        rw [he]; push_cast
        rw [hyx (i + 1) hi, hyx i (by omega), hyx 1 (by omega), hyx 0 (by omega)]
        push_cast; ring
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hz
      have habs : |((y (i + 1) : ℤ) - y i - e)| < (p : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have := Int.eq_zero_of_abs_lt_dvd hdvd habs
      omega
    have hlin : ∀ i, i < k → (y i : ℤ) = y 0 + i * e := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have := hcons i hi
        have := ih (by omega)
        push_cast; linarith
    have he0 : e ≠ 0 := by
      intro he0
      apply hd
      have h10 : (y 1 : ZMod p) = y 0 := by
        have : y 1 = y 0 := by omega
        rw [this]
      rw [hyx 1 (by omega), hyx 0 (by omega)] at h10
      push_cast at h10
      linear_combination h10
    rcases lt_or_gt_of_ne he0 with hneg | hpos
    · -- negative step: read the progression backwards from y (k-1)
      apply no_positive_step (A := (S : Set ℕ)) (by omega) hfree
      refine ⟨y (k - 1), e.natAbs, by omega, fun j hj => ?_⟩
      have hj' := hlin (k - 1 - j) (by omega)
      have hk1 := hlin (k - 1) (by omega)
      have hval : y (k - 1) + j * e.natAbs = y (k - 1 - j) := by
        have hb := hyb (k - 1 - j) (by omega)
        zify [show j ≤ k - 1 by omega] at hj' hk1 ⊢
        rw [abs_of_neg hneg, hk1, hj']; ring
      rw [hval]; exact Finset.mem_coe.2 (hyS _ (by omega))
    · apply no_positive_step (A := (S : Set ℕ)) (by omega) hfree
      refine ⟨y 0, e.natAbs, by omega, fun j hj => ?_⟩
      have hj' := hlin j hj
      have hval : y 0 + j * e.natAbs = y j := by
        zify
        rw [abs_of_pos hpos, hj']
      rw [hval]; exact Finset.mem_coe.2 (hyS _ hj)

end OMAStepR3H1R1H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1.H2 :=
  OMAStepR3H1R1H2.step

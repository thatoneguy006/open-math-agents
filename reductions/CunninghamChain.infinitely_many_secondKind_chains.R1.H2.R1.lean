import OMAReductions.R_CunninghamChain_infinitely_many_secondKind_chains_R1
import Mathlib.FieldTheory.Finite.Basic

/-!
Take the final segment of a long prime prefix, extended to its first nonprime.
The starting primes of these final segments are unbounded because the
second-kind recurrence increases by at least one at each step from any prime.
Fermat's little theorem supplies a nonprime term for every starting value.
-/

namespace OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1

open CunninghamChain

private theorem secondKind_suffix (p d i : ℕ) :
    secondKindTerm (secondKindTerm p d) i = secondKindTerm p (d + i) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun q => 2 * q - 1) ih

private theorem secondKind_grows (p i : ℕ) (hp : 2 ≤ p) :
    i + 2 ≤ secondKindTerm p i := by
  induction i with
  | zero => exact hp
  | succ i ih =>
    change i + 1 + 2 ≤ 2 * secondKindTerm p i - 1
    omega

theorem secondKind_closed (p i : ℕ) (hp : 0 < p) :
    secondKindTerm p i = 2 ^ i * (p - 1) + 1 := by
  induction i with
  | zero =>
    simp only [secondKindTerm, pow_zero, one_mul]
    omega
  | succ i hi =>
    rw [secondKindTerm, hi, pow_succ]
    calc
      2 * (2 ^ i * (p - 1) + 1) - 1 = 2 * (2 ^ i * (p - 1)) + 1 := by omega
      _ = 2 ^ i * 2 * (p - 1) + 1 := by ac_rfl

/-- The open input asks for just one prime prefix of each length. -/
def H1 : Prop := ∀ L : ℕ, ∃ p : ℕ, ∀ i < L, (secondKindTerm p i).Prime

/-- Every starting value eventually encounters a nonprime term. -/
def H2 : Prop := ∀ p : ℕ, ∃ i : ℕ, ¬ (secondKindTerm p i).Prime

theorem exact_chains (hprefix : H1) (htermination : H2) (r : ℕ) (hr : 0 < r) :
    Set.Infinite {p : ℕ | IsSecondKindChainOfLength p r} := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨p, hp⟩ := hprefix (B + r + 1)
  have hpPrime : p.Prime := hp 0 (by omega)
  let j := Nat.find (htermination p)
  have hbad : ¬ (secondKindTerm p j).Prime := Nat.find_spec (htermination p)
  have hj : B + r + 1 ≤ j := Nat.le_of_not_gt (fun h => hbad (hp j h))
  refine ⟨secondKindTerm p (j - r), ⟨by omega, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [secondKind_suffix]
    by_contra h
    exact Nat.find_min (htermination p) (by omega : j - r + i < j) h
  · rw [secondKind_suffix, Nat.sub_add_cancel (by omega : r ≤ j)]
    exact hbad
  · have h := secondKind_grows p (j - r) hpPrime.two_le
    omega

theorem main : H1 → H2 → OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1.H2 :=
  fun hprefix htermination r hr => exact_chains hprefix htermination r (by omega)

theorem termination : H2 := by
  intro p
  by_cases hp : p.Prime
  · by_cases htwo : p = 2
    · subst p
      exact ⟨3, by decide⟩
    · have hcop : Nat.Coprime 2 p :=
        (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm htwo)
      have hpTwo := hp.two_le
      have hpow := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
      have hmod : 2 ^ (p - 1) * (p - 1) + 1 ≡ 0 [MOD p] := by
        have h := (hpow.mul (Nat.ModEq.refl (p - 1))).add (Nat.ModEq.refl 1)
        rw [one_mul, Nat.sub_add_cancel hp.one_lt.le] at h
        exact h.trans (by simp [Nat.ModEq])
      refine ⟨p - 1, ?_⟩
      rw [secondKind_closed p (p - 1) hp.pos]
      have hpowgt : 1 < (2 : ℕ) ^ (p - 1) := one_lt_pow₀ (by decide) (by omega)
      have hbound := Nat.mul_le_mul_right (p - 1) (show 2 ≤ (2 : ℕ) ^ (p - 1) by omega)
      exact Nat.not_prime_of_dvd_of_lt (Nat.modEq_zero_iff_dvd.mp hmod) hp.two_le (by omega)
  · exact ⟨0, hp⟩

/-- Arbitrarily long finite prime prefixes suffice for the remaining exact-length cases. -/
theorem of_prime_prefixes : H1 → OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1.H2 :=
  fun h => main h termination

end OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1

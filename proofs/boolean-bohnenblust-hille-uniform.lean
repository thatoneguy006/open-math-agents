import OMAStatements.S_boolean_bohnenblust_hille_uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Seven leaves in a Boolean Bohnenblust–Hille construction

Credit: @thatoneguy006
Reference: Tanaka, https://hexagonmath.org/pdf/2612.03364v1, sections 2–4
(the selector and Koshta's cyclic seed). We use a successor in the cycle
instead of a predecessor. The improvement comes from mixing unequal degrees
to combine three leaves with four, avoiding the power-of-two restriction.
-/

open OMA.S_boolean_bohnenblust_hille_uniform
namespace Seven

lemma unit_sg (b : Bool) : |sg b| = 1 := by cases b <;> decide

variable {V I J W K L : Type} [Fintype J] [Fintype L]

def pairWord (t : J → V) (u : L → W) (a b : Bool) :
    J ⊕ L → (Bool × V) ⊕ (Bool × W) :=
  Sum.elim (fun j => Sum.inl (a, t j)) (fun l => Sum.inr (b, u l))

lemma splitWal (t : J → V) (u : L → W) (a b : Bool) (x) :
    wal (pairWord t u a b) x =
    wal t (fun v => x (.inl (a,v))) * wal u (fun w => x (.inr (b,w))) := by
  simp [wal, pairWord, Fintype.prod_sum_type]

variable [DecidableEq V] [DecidableEq W]

lemma leftTest (t : J → V) (u : L → W) (a b k : Bool) (v : V) :
    sig (pairWord t u a b) (.inl (k,v)) = if a = k then sig t v else 1 := by
  unfold sig
  rw [splitWal]
  by_cases h : a = k <;> simp [h, wal, sg]

lemma rightTest (t : J → V) (u : L → W) (a b k : Bool) (w : W) :
    sig (pairWord t u a b) (.inr (k,w)) = if b = k then sig u w else 1 := by
  unfold sig
  rw [splitWal]
  by_cases h : b = k <;> simp [h, wal, sg]

lemma estimate (a b u v M N : ℤ) (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hu : |u| ≤ N) (hv : |v| ≤ N) :
    |a * (u+v) + b * (u-v)| ≤ 2*M*N := by
  have h : |u+v| + |u-v| ≤ 2*N := by
    simp only [abs_eq_max_neg] at *
    omega
  calc
    _ ≤ |a * (u+v)| + |b * (u-v)| := abs_add_le _ _
    _ ≤ M * |u+v| + M * |u-v| := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    _ ≤ M * (2*N) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left h ((abs_nonneg _).trans ha)
    _ = _ := by ring


lemma mix {d e m n p q : ℕ} (P : Witness d m p) (Q : Witness e n q) :
    Witness (d+e) (2*m*n) (4*p*q) := by
  obtain ⟨A,B,C,_,_,_,_,t,c,hd,hp,hc,ht,ht',hP⟩ := P
  obtain ⟨D,E,F,_,_,_,_,u,r,he,hq,hr,hu,hu',hQ⟩ := Q
  refine ⟨(Bool × A) ⊕ (Bool × D), Bool × Bool × B × E, C ⊕ F,
    inferInstance, inferInstance, inferInstance, inferInstance,
    fun ⟨a,b,i,j⟩ => pairWord (t i) (u j) a b,
    fun ⟨a,b,i,j⟩ => sg (a && b) * c i * r j, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hd, he]
  · simp [hp, hq]
    ring
  · rintro ⟨a,b,i,j⟩
    simp [abs_mul, unit_sg, hc, hr]
  · rintro ⟨a,b,i,j⟩ ⟨a',b',i',j'⟩ h
    have l := fun v => congrFun h (.inl (a,v))
    have k := fun w => congrFun h (.inr (b,w))
    simp only [leftTest, rightTest, if_true] at l k
    have ha : a' = a := by
      by_contra hn
      obtain ⟨v,hv⟩ := ht' i
      exact hv (by simpa [hn] using l v)
    have hb : b' = b := by
      by_contra hn
      obtain ⟨v,hv⟩ := hu' j
      exact hv (by simpa [hn] using k v)
    subst a' b'
    have hi := ht (show sig (t i) = sig (t i') by funext v; simpa using l v)
    have hj := hu (show sig (u j) = sig (u j') by funext v; simpa using k v)
    rw [hi, hj]
  · rintro ⟨a,b,i,j⟩
    obtain ⟨v,hv⟩ := ht' i
    exact ⟨.inl (a,v), by simpa only [leftTest, if_true] using hv⟩
  · intro x
    let f (a : Bool) := ∑ i, c i * wal (t i) (fun v => x (.inl (a,v)))
    let g (b : Bool) := ∑ j, r j * wal (u j) (fun w => x (.inr (b,w)))
    have dist (a b : Bool) :
        (∑ i, ∑ j, sg (a && b) * c i * r j * wal (pairWord (t i) (u j) a b) x) =
        sg (a && b) * f a * g b := by
      simp only [f, g, splitWal, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    have H := estimate (f false) (f true) (g false) (g true) m n
      (hP _) (hP _) (hQ _) (hQ _)
    simp only [Fintype.sum_prod_type, dist, Fintype.sum_bool, Nat.cast_mul,
      Nat.cast_ofNat]
    convert H using 2
    simp [sg]
    ring

abbrev Site := Fin 8
abbrev Bits := Site → Bool
abbrev Coord := Site ⊕ (Site × Bool)
abbrev Proper := {a : Bits // a ≠ fun _ => true}

lemma around {P : Site → Prop} (step : ∀ i, P i → P (i+1)) (i : Site) (h : P i) :
    ∀ j, P j := by
  have aux (n : ℕ) : P (i + n • (1 : Site)) := by
    induction n with
    | zero => simpa
    | succ k ih => simpa [succ_nsmul, add_assoc] using step _ ih
  intro j
  have e : ∀ x : Site, x.val • (1 : Site) = x := by decide
  simpa [e] using aux (j-i).val

def tip (a : Bits) (i : Site) (b : Bool) : Coord :=
  if a i then .inl (if b then i+1 else i) else .inr (i,b)

def word (a b : Bits) (i : Site) := tip a i (b i)

lemma priv (a b : Bits) (i : Site) (u : Bool) :
    sig (word a b) (.inr (i,u)) = if a i = false ∧ b i = u then -1 else 1 := by
  unfold sig wal
  have e (j : Site) :
      sg (decide (word a b j = Sum.inr (i,u))) =
      if j = i then (if a i = false ∧ b i = u then (-1:ℤ) else 1) else 1 := by
    by_cases h : j = i
    · subst j
      cases h' : a i <;> simp [word, tip, h', sg]
    · cases h' : a j <;> simp [word, tip, h', sg, h]
  simp only [e, Finset.prod_ite_eq', Finset.mem_univ, if_true]

lemma pub (a b : Bits) (i : Site) :
    sig (word a b) (.inl (i+1)) =
    sg (a i && b i) * sg (a (i+1) && !(b (i+1))) := by
  unfold sig wal
  have e (j : Site) :
      sg (decide (word a b j = Sum.inl (i+1))) =
      (if j = i then sg (a j && b j) else 1) *
      (if j = i+1 then sg (a j && !(b j)) else 1) := by
    cases ha : a j <;> cases hb : b j <;> simp [word, tip, ha, hb, sg]
  simp only [e, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

lemma missing (a : Proper) : ∃ i, a.val i = false := by
  by_contra! h
  exact a.property (funext fun i => by simpa using h i)

lemma inj : Function.Injective
    (fun p : Proper × Bits => sig (word p.1.val p.2)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change sig (word a.val b) = sig (word c.val d) at h
  have eqp (i : Site) (u : Bool) := congrFun h (.inr (i,u))
  simp only [priv] at eqp
  have agree (i : Site) : a.val i = c.val i ∧ (a.val i = false → b i = d i) := by
    have table : ∀ A B C D : Bool,
        (∀ u : Bool, (if A = false ∧ B = u then (-1:ℤ) else 1) =
          (if C = false ∧ D = u then (-1:ℤ) else 1)) →
        A = C ∧ (A = false → B = D) := by decide
    exact table _ _ _ _ (eqp i)
  have ac : a = c := Subtype.ext (funext fun i => (agree i).1)
  subst c
  have step (i : Site) (hi : b i = d i) : b (i+1) = d (i+1) := by
    cases ha : a.val (i+1) with
    | false => exact (agree _).2 ha
    | true =>
      have e := congrFun h (.inl (i+1))
      rw [pub, pub, hi, ha] at e
      have ne : sg (a.val i && d i) ≠ 0 := by unfold sg; split <;> decide
      have eq := mul_left_cancel₀ ne e
      have invert : ∀ u v : Bool, sg (true && !u) = sg (true && !v) → u = v := by decide
      exact invert _ _ eq
  obtain ⟨i,hi⟩ := missing a
  rw [show b = d from funext (around (P := fun j => b j = d j) step i ((agree i).2 hi))]


def twist (i : Site) : ℤ := if i = 0 then -1 else 1

def pol (a : Bits) (i : Site) : ℤ := twist i * sg (!(a (i+1)))

def edge (a : Bits) (x : Coord → Bool) (i : Site) : ℤ :=
  sg (x (tip a i false)) + pol a i * sg (x (tip a i true))

def block (a : Bits) (x : Coord → Bool) : ℤ := ∏ i, edge a x i

def weight (a b : Bits) : ℤ := ∏ i, if b i then pol a i else 1

lemma unit_pol (a : Bits) (i : Site) : |pol a i| = 1 := by
  rw [pol, abs_mul, unit_sg, mul_one]
  unfold twist
  split <;> decide

lemma coeff (a b : Bits) : |weight a b| = 1 := by
  rw [weight, Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  split
  · exact unit_pol a i
  · exact abs_one

lemma expansion (a : Bits) (x : Coord → Bool) :
    (∑ b : Bits, weight a b * wal (word a b) x) = block a x := by
  let F := fun (i : Site) (b : Bool) => (if b then pol a i else 1) * sg (x (tip a i b))
  have h : block a x = ∏ i, ∑ b, F i b := by
    simp only [block, edge, Fintype.sum_bool, F, if_true, Bool.false_eq_true,
      if_false, one_mul, add_comm]
  rw [h, Fintype.prod_sum]
  simp only [F, Finset.prod_mul_distrib, weight, wal, word]

lemma small (a : Bits) (x : Coord → Bool) : |block a x| ≤ 256 := by
  rw [block, Finset.abs_prod]
  calc
    _ ≤ ∏ _ : Site, (2:ℤ) := by
      apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      intro i _
      unfold edge
      apply (abs_add_le _ _).trans
      rw [abs_mul, unit_pol, unit_sg, unit_sg]
      decide
    _ = 256 := by simp [Site]

lemma live {a : Bits} {x : Coord → Bool} (h : block a x ≠ 0) (i : Site) :
    sg (x (tip a i false)) * sg (x (tip a i true)) = pol a i := by
  have hn := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
  have k : ∀ u v : Bool, ∀ p : ℤ, |p| = 1 → sg u + p * sg v ≠ 0 → sg u * sg v = p := by
    intro u v p
    cases u <;> cases v <;> simp [sg, abs_eq_max_neg] <;> omega
  exact k _ _ _ (unit_pol a i) hn

lemma cycleProd (f : Site → Bool) : (∏ i, sg (f i) * sg (f (i+1))) = 1 := by
  rw [Finset.prod_mul_distrib]
  have h : (∏ i, sg (f (i+1))) = ∏ i, sg (f i) :=
    Equiv.prod_comp (Equiv.addRight (1 : Site)) (fun i => sg (f i))
  rw [h, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases f i <;> decide


lemma unique {a c : Bits} {x : Coord → Bool} (h : block a x ≠ 0) (k : block c x ≠ 0) :
    a = c := by
  have step (i : Site) (e : a i = c i) : a (i+1) = c (i+1) := by
    have ha := live h i
    have hc := live k i
    simp only [tip, e, pol] at ha hc
    have nt : twist i ≠ 0 := by unfold twist; split <;> decide
    have inv : ∀ u v : Bool, sg (!u) = sg (!v) → u = v := by decide
    exact inv _ _ (mul_left_cancel₀ nt (ha.symm.trans hc))
  by_contra hn
  have comp (i : Site) : c i = !(a i) := by
    have ne : a i ≠ c i := fun e =>
      hn (funext (around (P := fun j => a j = c j) step i e))
    revert ne
    cases a i <;> cases c i <;> decide
  let z : Site → Bool := fun i => x (.inl i)
  have e (i : Site) :
      sg (z i) * sg (z (i+1)) = twist i * (sg (a i) * sg (a (i+1))) := by
    cases hi : a i with
    | false =>
      simpa [z, tip, hi, comp, pol, sg] using live k i
    | true =>
      have neg : ∀ b : Bool, sg (!b) = -sg b := by decide
      simpa [z, tip, hi, pol, neg, show sg true = -1 by decide] using live h i
  have eq := congrArg (fun f : Site → ℤ => ∏ i, f i) (funext e)
  rw [cycleProd z, Finset.prod_mul_distrib, cycleProd a, mul_one] at eq
  simp [twist] at eq

lemma supBound (x : Coord → Bool) :
    |∑ a : Proper, block a.val x| ≤ 256 := by
  by_cases h : ∃ a : Proper, block a.val x ≠ 0
  · obtain ⟨a,ha⟩ := h
    rw [Finset.sum_eq_single a]
    · exact small _ _
    · intro b _ ne
      by_contra hb
      exact ne (Subtype.ext (unique hb ha))
    · simp
  · push Not at h
    simp [h]

lemma seed : Witness 8 256 65280 := by
  refine ⟨Coord, Proper × Bits, Site, inferInstance, inferInstance, inferInstance,
    inferInstance, fun p => word p.1.val p.2, fun p => weight p.1.val p.2,
    Fintype.card_fin _, ?_, fun p => coeff _ _, inj, ?_, ?_⟩
  · have count : Fintype.card Proper = 255 := by
      rw [show Fintype.card Proper = _ from Fintype.card_subtype_compl
        (fun a : Bits => a = fun _ => true)]
      simp [Bits, Site]
    rw [Fintype.card_prod, count]
    simp [Bits, Site]
  · rintro ⟨a,b⟩
    obtain ⟨i,hi⟩ := missing a
    exact ⟨.inr (i,b i), by simp [priv, hi]⟩
  · intro x
    rw [Fintype.sum_prod_type]
    simp only [expansion]
    exact supBound x

end Seven

theorem OMA.solution : type_of% @OMA.S_boolean_bohnenblust_hille_uniform.main := by
  have two := Seven.mix Seven.seed Seven.seed
  have seven := Seven.mix (Seven.mix two Seven.seed) (Seven.mix two two)
  refine ⟨_, _, ?_, seven, ?_⟩ <;> decide +kernel

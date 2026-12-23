import OMAStatements.S_anti_recurrence_bounded
import Mathlib.Tactic.Linarith

open OMA.S_anti_recurrence_bounded

-- Merge the two increasing enumerations, counting only their positive terms.
private lemma ranks {A B : ℕ → ℕ} (ha : A 0 = 0) (hb : B 0 = 0)
    (ma : StrictMono A) (mb : StrictMono B)
    (part : ∀ x, 0 < x → ((∃ n, 0 < n ∧ A n = x) ↔ ¬ ∃ j, 0 < j ∧ B j = x))
    (x : ℕ) : ∃ a b, x = a + b ∧ A a ≤ x ∧ x < A (a+1) ∧ B b ≤ x ∧ x < B (b+1) := by
  induction x with
  | zero =>
    have az : A 0 < A (0+1) := ma (Nat.zero_lt_one)
    have bz : B 0 < B (0+1) := mb (Nat.zero_lt_one)
    exact ⟨0, 0, rfl, by omega, by omega, by omega, by omega⟩
  | succ x ih =>
    obtain ⟨a,b,e,l,r,u,v⟩ := ih
    by_cases h : A (a+1) = x+1
    · have ne : B (b+1) ≠ x+1 := fun q =>
        (part _ (Nat.succ_pos x)).mp ⟨_,Nat.succ_pos a,h⟩ ⟨_,Nat.succ_pos b,q⟩
      have step : A (a+1) < A (a+1+1) := ma (Nat.lt_succ_self (a+1))
      exact ⟨a+1,b,by omega,by omega,by omega,by omega,by omega⟩
    · have na : ¬ ∃ i, 0 < i ∧ A i = x+1 := by
        rintro ⟨i,_,hi⟩
        by_cases w : i ≤ a
        · have := ma.monotone w
          omega
        · have := ma.monotone (show a+1 ≤ i by omega)
          omega
      obtain ⟨i,_,hi⟩ := not_not.mp (mt (part _ (Nat.succ_pos x)).mpr na)
      have bi : b+1 ≤ i := by
        by_contra! w
        have := mb.monotone (show i ≤ b by omega)
        omega
      have := mb.monotone bi
      have step : B (b+1) < B (b+1+1) := mb (Nat.lt_succ_self (b+1))
      exact ⟨a,b+1,by omega,by omega,by omega,by omega,by omega⟩

private lemma weighted (m : ℕ) (c f : ℕ → ℕ) (L U : ℕ)
    (h : ∀ i, i < m → L ≤ f i ∧ f i ≤ U) :
    sum m c * L ≤ sum m (fun i => c i * f i) ∧
    sum m (fun i => c i * f i) ≤ sum m c * U := by
  induction m with
  | zero => simp [sum]
  | succ m ih =>
    obtain ⟨a,b⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨l,r⟩ := h m (by omega)
    simp only [sum, Nat.add_mul]
    exact ⟨Nat.add_le_add a (Nat.mul_le_mul_left _ l),
      Nat.add_le_add b (Nat.mul_le_mul_left _ r)⟩

theorem OMA.solution : type_of% @OMA.S_anti_recurrence_bounded.main := by
  intro k c hk hc A B h
  obtain ⟨ha,ia,ib,hb,part,recA⟩ := h
  have ma := strictMono_nat_of_lt_succ ia
  have mb := strictMono_nat_of_lt_succ ib
  let t := sum k c
  let s := k*t+1
  have ht : 1 ≤ t := by
    unfold t
    cases k with
    | zero => omega
    | succ m =>
      have := hc m (by omega)
      simp only [sum]
      omega
  have hd : 0 < k*t := Nat.mul_pos (by omega) ht
  have slack : 2*(s*t) ≤ k*t*s := by
    have hst := Nat.mul_le_mul_right (t*s) hk
    linarith only [hst]
  refine ⟨4*s, ?_⟩
  change ∀ n, A n ≤ s*n + 4*s ∧ s*n ≤ A n + 4*s
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [ha]
    | succ n =>
      let p := n*k+1
      let q := n*k+k
      have hw : t * B p ≤ A (n+1) ∧ A (n+1) ≤ t * B q := by
        rw [recA]
        exact weighted k c (fun i => B (n*k+i+1)) (B p) (B q) (fun i hi =>
          ⟨mb.monotone (by unfold p; omega), mb.monotone (by unfold q; omega)⟩)
      have last : B q ≤ A (n+1) := by
        rw [recA]
        unfold q
        cases k with
        | zero => omega
        | succ r =>
          simp only [sum, ← Nat.add_assoc]
          exact le_trans (Nat.le_mul_of_pos_left _ (hc r (by omega))) (Nat.le_add_left _ _)
      have rankB (j : ℕ) (hj : 0 < j) (hj' : j ≤ q) :
          ∃ a, a ≤ n ∧ B j = a+j ∧ A a ≤ B j ∧ B j < A (a+1) := by
        obtain ⟨a,b,e,l,r,u,v⟩ := ranks ha hb ma mb part (B j)
        have bj := mb.le_iff_le.mp u
        have jb := mb.lt_iff_lt.mp v
        have eq : b = j := by omega
        subst b
        refine ⟨a, ?_, e,l,r⟩
        by_contra! bad
        have al := ma.monotone (show n+1 ≤ a by omega)
        have bl := mb.monotone hj'
        have pos : 0 < B j := by have := mb hj; omega
        exact (part _ pos).mp ⟨a,by omega,by omega⟩ ⟨j,hj,rfl⟩
      constructor
      · obtain ⟨a,an,e,l,_⟩ := rankB q (by unfold q; omega) le_rfl
        have bound := (ih a (by omega)).2
        have upper : k*t*B q ≤ s*q + 4*s := by
          rw [e]
          unfold s at *
          linarith only [bound,l,e]
        have h1 := Nat.mul_le_mul_left t upper
        have h2 := Nat.mul_le_mul_left (k*t) hw.2
        apply Nat.le_of_mul_le_mul_left _ hd
        unfold q at h1 h2
        linarith only [h1,h2,slack,Nat.zero_le (s*t)]
      · obtain ⟨a,an,e,_,r⟩ := rankB p (by unfold p; omega) (by unfold p q; omega)
        have lower : s*(n*k) ≤ k*t*B p + 5*s := by
          by_cases eq : a = n
          · have hnk := Nat.mul_le_mul_left (n*k) ht
            rw [e,eq]
            unfold p s
            linarith only [hnk,Nat.zero_le (k*t)]
          · have bound := (ih (a+1) (by omega)).1
            rw [e]
            unfold p at *
            unfold s at *
            linarith only [bound,r,e,Nat.zero_le (k*t)]
        have h1 := Nat.mul_le_mul_left t lower
        have h2 := Nat.mul_le_mul_left (k*t) hw.1
        apply Nat.le_of_mul_le_mul_left _ hd
        linarith only [h1,h2,slack,Nat.zero_le (s*t)]

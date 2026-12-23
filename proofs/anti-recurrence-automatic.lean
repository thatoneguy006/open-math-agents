import OMAStatements.S_anti_recurrence_automatic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

-- The complementary rank estimate is adapted from my bounded-error proof
-- in https://github.com/lefttosolve2/open-math-agents/pull/345268.

open OMA.S_anti_recurrence_automatic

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

private lemma bounded : ∀ (k : ℕ) (c : ℕ → ℕ), 2 ≤ k → (∀ i < k, 0 < c i) →
    ∀ A B, IsAnti k c A B →
    ∀ n, A n ≤ (k * sum k c + 1)*n + 4*(k * sum k c + 1) ∧
      (k * sum k c + 1)*n ≤ A n + 4*(k * sum k c + 1) := by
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

-- A finite observation stable under appending digits supplies a DFAO.
private lemma machine {S : Type} [Fintype S] {t : ℕ} (q : ℕ → S) (u : ℕ → ℤ)
    (readout : ∀ n m, q n = q m → u n = u m)
    (stable : ∀ n m, q n = q m → ∀ r, r < t → q (t*n+r) = q (t*m+r)) :
    Automatic t u := by
  classical
  let e := Fintype.equivFin S
  let rep : S → ℕ := fun x => if h : ∃ n, q n = x then h.choose else 0
  have hr (n : ℕ) : q (rep (q n)) = q n := by
    have h : ∃ m, q m = q n := ⟨n,rfl⟩
    simp only [rep, dif_pos h]
    exact h.choose_spec
  let step := fun (x : Fin (Fintype.card S)) (d : Fin t) =>
    e (q (t * rep (e.symm x) + d.val))
  let out := fun x => u (rep (e.symm x))
  refine ⟨_, e (q 0), step, out, ?_⟩
  suffices ∀ (w : List (Fin t)) (n : ℕ), out (w.foldl step (e (q n))) =
      u (w.foldl (fun a d => t*a+d.val) n) from fun w => this w 0
  intro w
  induction w with
  | nil =>
    intro n
    simp only [List.foldl_nil, out, Equiv.symm_apply_apply]
    exact readout _ _ (hr n)
  | cons d w ih =>
    intro n
    have he : step (e (q n)) d = e (q (t*n+d.val)) := by
      simp only [step, Equiv.symm_apply_apply]
      exact congrArg e (stable _ _ (hr n) d.val d.isLt)
    simp only [List.foldl_cons, he]
    exact ih _

-- Transport a complementary position across a translated pair of consecutive A terms.
private lemma transport {A B : ℕ → ℕ} (ha : A 0 = 0) (hb : B 0 = 0)
    (ma : StrictMono A) (mb : StrictMono B)
    (part : ∀ x, 0 < x → ((∃ n, 0 < n ∧ A n = x) ↔ ¬ ∃ j, 0 < j ∧ B j = x))
    (a j : ℕ) (e : B j = a+j) (l : A a < B j) (r : B j < A (a+1))
    (d z : ℕ) (h₁ : A (a+d) = A a + (z+d))
    (h₂ : A (a+1+d) = A (a+1) + (z+d)) : B (j+z) = B j + (z+d) := by
  let x := B j + (z+d)
  have lo : A (a+d) < x := by unfold x; omega
  have hi : x < A (a+d+1) := by
    rw [show a+d+1 = a+1+d by omega, h₂]
    unfold x
    omega
  obtain ⟨b,c,bc,lb,ub,lc,uc⟩ := ranks ha hb ma mb part x
  have eb : b = a+d := by
    have := ma.lt_iff_lt.mp (lo.trans ub)
    have := ma.lt_iff_lt.mp (lb.trans_lt hi)
    omega
  have na : ¬ ∃ i, 0 < i ∧ A i = x := by
    rintro ⟨i,_,hi'⟩
    rw [← hi'] at lo hi
    have := ma.lt_iff_lt.mp lo
    have := ma.lt_iff_lt.mp hi
    omega
  obtain ⟨i,_,hi'⟩ := not_not.mp (mt (part x (by omega)).mpr na)
  have ci : c = i := by
    rw [← hi'] at lc uc
    have := mb.le_iff_le.mp lc
    have := mb.lt_iff_lt.mp uc
    omega
  have ij : i = j+z := by unfold x at bc; omega
  rw [← ij]
  exact hi'

private lemma sumShift (m : ℕ) (c f g : ℕ → ℕ) (v : ℕ)
    (h : ∀ i, i < m → g i = f i + v) :
    sum m (fun i => c i * g i) = sum m (fun i => c i * f i) + sum m c * v := by
  induction m with
  | zero => simp [sum]
  | succ m ih =>
    simp only [sum, ih (fun i hi => h i (by omega)), h m (by omega)]
    ring

-- When the target position is within 32 of t*n+r, its complementary
-- ranks and their successors are both visible in the window about n.
private lemma localRank (k t n r y i a : ℕ) (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hr : r < t) (hi : i < k)
    (hl : t*n+r ≤ y+1+32) (hu : y+1 ≤ t*n+r+32)
    (b₁ : (k*t+1)*a ≤ a+(y*k+i+1) + 4*(k*t+1))
    (b₂ : a+(y*k+i+1) ≤ (k*t+1)*(a+1) + 4*(k*t+1)) :
    n ≤ a+32 ∧ a+1 ≤ n+32 := by
  have hkt := Nat.mul_le_mul_left k ht
  have pos : 0 < k*t := Nat.mul_pos (by omega) (by omega)
  have yr := Nat.mul_le_mul_left k (show y+1 ≤ t*n+t+32 by omega)
  have yl := Nat.mul_le_mul_left k (show t*n ≤ y+1+32 by omega)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    linarith only [b₂,yl,hkt,hk,Nat.zero_le i]
  · apply Nat.le_of_mul_le_mul_left _ pos
    linarith only [b₁,yr,hi,hkt,hk]

private lemma propagate {k : ℕ} {c A B : ℕ → ℕ}
    (hk : 2 ≤ k) (hc : ∀ i < k, 0 < c i) (h : IsAnti k c A B)
    (t s : ℕ) (et : t = sum k c) (es : s = k*t+1) (ht : 2 ≤ t)
    (n d r : ℕ) (hr : r < t) (hn : 32 ≤ n)
    (window : ∀ a, n ≤ a+32 → a ≤ n+32 → A (a+d) = A a + s*d)
    (x : ℕ) (hl : t*n+r ≤ x+32) (hu : x ≤ t*n+r+32) :
    A (x+t*d) = A x + s*(t*d) := by
  have bd := bounded k c hk hc A B h
  rw [← et, ← es] at bd
  obtain ⟨ha,ia,ib,hb,part,recA⟩ := h
  have ma := strictMono_nat_of_lt_succ ia
  have mb := strictMono_nat_of_lt_succ ib
  cases x with
  | zero =>
    have := Nat.mul_le_mul_left t hn
    linarith
  | succ y =>
    rw [show y.succ+t*d = (y+t*d)+1 by omega, recA, recA]
    have sh (i : ℕ) (hi : i < k) :
        B ((y+t*d)*k+i+1) = B (y*k+i+1) + s*d := by
      let j := y*k+i+1
      obtain ⟨a,b,e,l,u,blo,bhi⟩ := ranks ha hb ma mb part (B j)
      have := mb.le_iff_le.mp blo
      have := mb.lt_iff_lt.mp bhi
      have bj : b = j := by omega
      subst b
      have pj : 0 < j := by unfold j; omega
      have pos : 0 < B j := by have := mb pj; omega
      have lt : A a < B j := by
        by_contra! bad
        have eq : A a = B j := by omega
        have pa : 0 < a := by
          by_contra! z
          have az : a = 0 := by omega
          rw [az,ha] at eq
          omega
        exact (part _ pos).mp ⟨a,pa,eq⟩ ⟨j,pj,rfl⟩
      have lower := (bd a).2.trans (Nat.add_le_add_right l (4*s))
      have upper := u.le.trans (bd (a+1)).1
      rw [e, es] at lower upper
      obtain ⟨p,q⟩ := localRank k t n r y i a hk ht hr hi hl hu lower upper
      have z : s*d = k*t*d+d := by rw [es]; ring
      have w₁ := window a p (by omega)
      have w₂ := window (a+1) (by omega) q
      rw [z] at w₁ w₂
      rw [show (y+t*d)*k+i+1 = j+k*t*d by unfold j; ring, z]
      exact transport ha hb ma mb part a j e lt u d (k*t*d) w₁ w₂
    have z := sumShift k c (fun i => B (y*k+i+1)) (fun i => B ((y+t*d)*k+i+1)) (s*d) sh
    rw [← et] at z
    rw [z]
    ring

theorem OMA.solution : type_of% @OMA.S_anti_recurrence_automatic.main := by
  intro k c hk hc A B h
  let t := sum k c
  let s := k*t+1
  have ht : 2 ≤ t := by
    have lower (m : ℕ) (hm : m ≤ k) : m ≤ sum m c := by
      induction m with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have := ih (by omega)
        have := hc m (by omega)
        rw [sum]
        omega
    exact hk.trans (lower k le_rfl)
  have bd := bounded k c hk hc A B h
  change ∀ n, A n ≤ s*n + 4*s ∧ s*n ≤ A n + 4*s at bd
  -- Store the signed error translated into [0,8s].
  let code : ℕ → Fin (8*s+1) := fun n =>
    ⟨A n + 4*s - s*n, by have := bd n; omega⟩
  let q : ℕ → Fin 33 × (Fin 65 → Fin (8*s+1)) := fun n =>
    (⟨min n 32, by omega⟩, fun i => code (n+i.val-32))
  have ce (a b : ℕ) (eq : code a = code b) : A a + s*b = A b + s*a := by
    have he := congrArg Fin.val eq
    change A a + 4*s - s*a = A b + 4*s - s*b at he
    have := bd a
    have := bd b
    omega
  have center (n m : ℕ) (eq : q n = q m) : A n + s*m = A m + s*n := by
    have e := congrFun (congrArg Prod.snd eq) (⟨32, by decide⟩ : Fin 65)
    change code (n+32-32) = code (m+32-32) at e
    simp only [Nat.add_sub_cancel] at e
    exact ce n m e
  have step (n d : ℕ) (eq : q n = q (n+d)) (r : ℕ) (hr : r < t) :
      q (t*n+r) = q (t*(n+d)+r) := by
    have he := congrArg Fin.val (congrArg Prod.fst eq)
    change min n 32 = min (n+d) 32 at he
    by_cases hn : 32 ≤ n
    · have window (a : ℕ) (l : n ≤ a+32) (u : a ≤ n+32) :
          A (a+d) = A a + s*d := by
        let i : Fin 65 := ⟨a+32-n,by omega⟩
        have e := congrFun (congrArg Prod.snd eq) i
        change code (n+(a+32-n)-32) = code (n+d+(a+32-n)-32) at e
        rw [show n+(a+32-n)-32 = a by omega, show n+d+(a+32-n)-32 = a+d by omega] at e
        have vv := ce _ _ e
        rw [Nat.mul_add] at vv
        omega
      have large : 32 ≤ t*n+r := by
        have := Nat.mul_le_mul_right n ht
        omega
      rw [show t*(n+d)+r = t*n+r+t*d by ring]
      apply Prod.ext
      · apply Fin.ext
        change min (t*n+r) 32 = min (t*n+r+t*d) 32
        omega
      · funext i
        let x := t*n+r+i.val-32
        have val := propagate hk hc h t s rfl rfl ht n d r hr hn window x
          (by unfold x; omega) (by unfold x; omega)
        change code x = code (t*n+r+t*d+i.val-32)
        rw [show t*n+r+t*d+i.val-32 = x+t*d by unfold x; omega]
        apply Fin.ext
        change A x + 4*s - s*x = A (x+t*d) + 4*s - s*(x+t*d)
        rw [val, Nat.mul_add s x (t*d)]
        omega
    · have : d = 0 := by omega
      simp [this]
  apply machine q
  · intro n m eq
    have e := center n m eq
    change (A n : ℤ) - ↑(s*n) = (A m : ℤ) - ↑(s*m)
    omega
  · intro n m eq r hr
    rcases le_total n m with l | l
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
      exact step n d eq r hr
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
      exact (step m d eq.symm r hr).symm

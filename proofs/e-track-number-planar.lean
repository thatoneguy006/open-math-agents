import OMAStatements.S_e_track_number_planar
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose

/-!
# Nine tracks are necessary for some planar triangulations

Problem: https://lefttosolve.com/cs/p/e-track-number-planar
Credit: @thatoneguy006
Source for the twelve-vertex graph and the order argument:
Pupyrev, https://arxiv.org/abs/1910.14153, Figure 4a and Theorem 3.
-/

namespace NineTracks

open OMA.S_e_track_number_planar Disk

variable {L : Layout} {a b c d : ℕ}

lemma cmp (L : Layout) (h : L.t a = L.t b) (k : a ≠ b) :
    L.p a < L.p b ∨ L.p b < L.p a :=
  lt_or_gt_of_ne (fun e => k (L.inj h e))

lemma push (L : Layout) (e : L.E a b) (f : L.E c d) (h : L.t a = L.t c)
    (k : L.t b = L.t d) (j : b ≠ d) (o : L.p a < L.p c) : L.p b < L.p d :=
  lt_of_le_of_ne (L.mono e f h k o) (fun r => j (L.inj k r))

/-- The following three arms of the triangulation are described in preorder.
Vertex numbers within the cone are u,b,a,c,v,e,h,w,f,i,d,g.
Here u,v,w are the vertices z₁,z₂,z₃ of Figure 4a. -/
def wedge (p q : Disk) := fork p q empty
def tip := wedge empty empty
def wing := wedge empty tip
def cone := wedge (wedge empty (wedge (wedge (wedge wing empty) (wedge wing empty))
    wing)) empty


structure Rose (L : Layout) (q : Fin 12 → ℕ) : Prop where
  ua : L.E (q 0) (q 2)
  ub : L.E (q 0) (q 1)
  ba : L.E (q 1) (q 2)
  ca : L.E (q 3) (q 2)
  cb : L.E (q 3) (q 1)
  vb : L.E (q 4) (q 1)
  vc : L.E (q 4) (q 3)
  eb : L.E (q 5) (q 1)
  ev : L.E (q 5) (q 4)
  hv : L.E (q 6) (q 4)
  he : L.E (q 6) (q 5)
  wc : L.E (q 7) (q 3)
  wa : L.E (q 7) (q 2)
  fc : L.E (q 8) (q 3)
  fw : L.E (q 8) (q 7)
  iw : L.E (q 9) (q 7)
  edgeIf : L.E (q 9) (q 8)
  da : L.E (q 10) (q 2)
  du : L.E (q 10) (q 0)
  gu : L.E (q 11) (q 0)
  gd : L.E (q 11) (q 10)

set_option maxHeartbeats 1700000 in
lemma partcab {q : Fin 12 → ℕ} (R : Rose L q) (J : Function.Injective q)
    (D : Fin 8) (_P : ∀ i, L.t (q i) = L.t (q 2) ∨ L.t (q i) = L.t (q 1) ∨ L.t (q i) = L.t (q 3) ∨ L.t (q i) = D)
    (hu : L.t (q 0) = L.t (q 3)) (hv : L.t (q 4) = L.t (q 2)) (hw : L.t (q 7) = L.t (q 1)) : False := by
  rcases cmp L hw (J.ne (by decide : (7 : Fin 12) ≠ 1)) with o0 | o0
  · exact lt_asymm (push L (L.symm R.vc) R.ua hu.symm hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) (push L R.wc (L.symm R.ub) hw hu.symm (J.ne (by decide : (3 : Fin 12) ≠ 0)) o0))
      (push L R.wa (L.symm R.vb) hw hv.symm (J.ne (by decide : (2 : Fin 12) ≠ 4)) o0)
  · exact lt_asymm (push L R.ua (L.symm R.vc) hu hv.symm (J.ne (by decide : (2 : Fin 12) ≠ 4)) (push L (L.symm R.ub) R.wc hw.symm hu (J.ne (by decide : (0 : Fin 12) ≠ 3)) o0))
      (push L (L.symm R.vb) R.wa hw.symm hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) o0)

set_option maxHeartbeats 1700000 in
lemma partcaD {q : Fin 12 → ℕ} (R : Rose L q) (J : Function.Injective q)
    (D : Fin 8) (P : ∀ i, L.t (q i) = L.t (q 2) ∨ L.t (q i) = L.t (q 1) ∨ L.t (q i) = L.t (q 3) ∨ L.t (q i) = D)
    (hu : L.t (q 0) = L.t (q 3)) (hv : L.t (q 4) = L.t (q 2)) (hw : L.t (q 7) = D) : False := by
  rcases cmp L hu (J.ne (by decide : (0 : Fin 12) ≠ 3)) with o0 | o0
  · have z : L.t (q 10) = L.t (q 1) ∨ L.t (q 10) = D := by
      have z₁ := L.proper R.da
      have z₂ := L.proper R.du
      rw [hu] at z₂
      rcases P 10 with H|H|H|H
      · exact False.elim (z₁ H)
      · exact Or.inl H
      · exact False.elim (z₂ H)
      · exact Or.inr H
    rcases z with hd | hd
    · have z : L.t (q 5) = L.t (q 3) ∨ L.t (q 5) = D := by
        have z₁ := L.proper R.eb
        have z₂ := L.proper R.ev
        rw [hv] at z₂
        rcases P 5 with H|H|H|H
        · exact False.elim (z₂ H)
        · exact False.elim (z₁ H)
        · exact Or.inl H
        · exact Or.inr H
      rcases z with he | he
      · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
          have z₁ := L.proper R.fc
          have z₂ := L.proper R.fw
          rw [hw] at z₂
          rcases P 8 with H|H|H|H
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₁ H)
          · exact False.elim (z₂ H)
        rcases z with hf | hf
        · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
            have z₁ := L.proper R.iw
            have z₂ := L.proper R.edgeIf
            rw [hw] at z₁
            rw [hf] at z₂
            rcases P 9 with H|H|H|H
            · exact False.elim (z₂ H)
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₁ H)
          rcases z with hi | hi
          · exact lt_asymm (push L (L.symm R.vb) R.edgeIf hi.symm (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L (L.symm R.ba) (L.symm R.edgeIf) hf.symm hi.symm (J.ne (by decide : (1 : Fin 12) ≠ 9)) (push L R.ua (L.symm R.fc) hu hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o0)))
              (push L (L.symm R.fc) R.ev he.symm (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.ca) (L.symm R.ev) hv.symm he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) (push L R.ua (L.symm R.vc) hu hv.symm (J.ne (by decide : (2 : Fin 12) ≠ 4)) o0)))
          · exact lt_asymm (push L (L.symm R.vc) R.edgeIf hi.symm (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L (L.symm R.ca) (L.symm R.edgeIf) hf.symm hi.symm (J.ne (by decide : (3 : Fin 12) ≠ 9)) (push L R.ua (L.symm R.fc) hu hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o0)))
              (push L (L.symm R.fc) R.ev he.symm (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.ca) (L.symm R.ev) hv.symm he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) (push L R.ua (L.symm R.vc) hu hv.symm (J.ne (by decide : (2 : Fin 12) ≠ 4)) o0)))
        · exact lt_asymm (push L (L.symm R.eb) R.fc hf.symm he (J.ne (by decide : (5 : Fin 12) ≠ 3)) (push L R.ub (L.symm R.fc) hu hf.symm (J.ne (by decide : (1 : Fin 12) ≠ 8)) o0))
            (push L (L.symm R.ca) (L.symm R.ev) hv.symm he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) (push L R.ua (L.symm R.vc) hu hv.symm (J.ne (by decide : (2 : Fin 12) ≠ 4)) o0))
      · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
          have z₁ := L.proper R.fc
          have z₂ := L.proper R.fw
          rw [hw] at z₂
          rcases P 8 with H|H|H|H
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₁ H)
          · exact False.elim (z₂ H)
        rcases z with hf | hf
        · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
            have z₁ := L.proper R.iw
            have z₂ := L.proper R.edgeIf
            rw [hw] at z₁
            rw [hf] at z₂
            rcases P 9 with H|H|H|H
            · exact False.elim (z₂ H)
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₁ H)
          rcases z with hi | hi
          · exact lt_asymm (push L (L.symm R.iw) R.eb (hw.trans he.symm) hi (J.ne (by decide : (9 : Fin 12) ≠ 1)) (push L (L.symm R.wa) (L.symm R.ev) hv.symm (hw.trans he.symm) (J.ne (by decide : (7 : Fin 12) ≠ 5)) (push L R.ua (L.symm R.vc) hu hv.symm (J.ne (by decide : (2 : Fin 12) ≠ 4)) o0)))
              (push L (L.symm R.ba) (L.symm R.edgeIf) hf.symm hi.symm (J.ne (by decide : (1 : Fin 12) ≠ 9)) (push L R.ua (L.symm R.fc) hu hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o0))
          · exact lt_asymm (push L (L.symm R.vc) R.edgeIf hi.symm (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L (L.symm R.ca) (L.symm R.edgeIf) hf.symm hi.symm (J.ne (by decide : (3 : Fin 12) ≠ 9)) (push L R.ua (L.symm R.fc) hu hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o0)))
              (push L (L.symm R.fw) R.ev (hw.trans he.symm) (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.wa) (L.symm R.ev) hv.symm (hw.trans he.symm) (J.ne (by decide : (7 : Fin 12) ≠ 5)) (push L R.ua (L.symm R.vc) hu hv.symm (J.ne (by decide : (2 : Fin 12) ≠ 4)) o0)))
        · exact lt_asymm (push L (L.symm R.eb) R.fw hf.symm (he.trans hw.symm) (J.ne (by decide : (5 : Fin 12) ≠ 7)) (push L R.ub (L.symm R.fc) hu hf.symm (J.ne (by decide : (1 : Fin 12) ≠ 8)) o0))
            (push L (L.symm R.wa) (L.symm R.ev) hv.symm (hw.trans he.symm) (J.ne (by decide : (7 : Fin 12) ≠ 5)) (push L R.ua (L.symm R.vc) hu hv.symm (J.ne (by decide : (2 : Fin 12) ≠ 4)) o0))
    · have z : L.t (q 5) = L.t (q 3) ∨ L.t (q 5) = D := by
        have z₁ := L.proper R.eb
        have z₂ := L.proper R.ev
        rw [hv] at z₂
        rcases P 5 with H|H|H|H
        · exact False.elim (z₂ H)
        · exact False.elim (z₁ H)
        · exact Or.inl H
        · exact Or.inr H
      rcases z with he | he
      · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
          have z₁ := L.proper R.fc
          have z₂ := L.proper R.fw
          rw [hw] at z₂
          rcases P 8 with H|H|H|H
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₁ H)
          · exact False.elim (z₂ H)
        rcases z with hf | hf
        · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
            have z₁ := L.proper R.iw
            have z₂ := L.proper R.edgeIf
            rw [hw] at z₁
            rw [hf] at z₂
            rcases P 9 with H|H|H|H
            · exact False.elim (z₂ H)
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₁ H)
          rcases z with hi | hi
          · exact lt_asymm (push L (L.symm R.vb) R.edgeIf hi.symm (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L (L.symm R.ba) (L.symm R.edgeIf) hf.symm hi.symm (J.ne (by decide : (1 : Fin 12) ≠ 9)) (push L R.ua (L.symm R.fc) hu hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o0)))
              (push L (L.symm R.fc) R.ev he.symm (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.ca) (L.symm R.ev) hv.symm he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) (push L R.ua (L.symm R.vc) hu hv.symm (J.ne (by decide : (2 : Fin 12) ≠ 4)) o0)))
          · exact lt_asymm (push L (L.symm R.vc) R.edgeIf hi.symm (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L (L.symm R.ca) (L.symm R.edgeIf) hf.symm hi.symm (J.ne (by decide : (3 : Fin 12) ≠ 9)) (push L R.ua (L.symm R.fc) hu hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o0)))
              (push L (L.symm R.fc) R.ev he.symm (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.ca) (L.symm R.ev) hv.symm he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) (push L R.ua (L.symm R.vc) hu hv.symm (J.ne (by decide : (2 : Fin 12) ≠ 4)) o0)))
        · exact lt_asymm (push L (L.symm R.eb) R.fc hf.symm he (J.ne (by decide : (5 : Fin 12) ≠ 3)) (push L R.ub (L.symm R.fc) hu hf.symm (J.ne (by decide : (1 : Fin 12) ≠ 8)) o0))
            (push L (L.symm R.ca) (L.symm R.ev) hv.symm he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) (push L R.ua (L.symm R.vc) hu hv.symm (J.ne (by decide : (2 : Fin 12) ≠ 4)) o0))
      · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
          have z₁ := L.proper R.fc
          have z₂ := L.proper R.fw
          rw [hw] at z₂
          rcases P 8 with H|H|H|H
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₁ H)
          · exact False.elim (z₂ H)
        rcases z with hf | hf
        · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
            have z₁ := L.proper R.iw
            have z₂ := L.proper R.edgeIf
            rw [hw] at z₁
            rw [hf] at z₂
            rcases P 9 with H|H|H|H
            · exact False.elim (z₂ H)
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₁ H)
          rcases z with hi | hi
          · exact lt_asymm (push L (L.symm R.iw) R.eb (hw.trans he.symm) hi (J.ne (by decide : (9 : Fin 12) ≠ 1)) (push L (L.symm R.wa) (L.symm R.ev) hv.symm (hw.trans he.symm) (J.ne (by decide : (7 : Fin 12) ≠ 5)) (push L R.ua (L.symm R.vc) hu hv.symm (J.ne (by decide : (2 : Fin 12) ≠ 4)) o0)))
              (push L (L.symm R.ba) (L.symm R.edgeIf) hf.symm hi.symm (J.ne (by decide : (1 : Fin 12) ≠ 9)) (push L R.ua (L.symm R.fc) hu hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o0))
          · exact lt_asymm (push L (L.symm R.vc) R.edgeIf hi.symm (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L (L.symm R.ca) (L.symm R.edgeIf) hf.symm hi.symm (J.ne (by decide : (3 : Fin 12) ≠ 9)) (push L R.ua (L.symm R.fc) hu hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o0)))
              (push L (L.symm R.fw) R.ev (hw.trans he.symm) (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.wa) (L.symm R.ev) hv.symm (hw.trans he.symm) (J.ne (by decide : (7 : Fin 12) ≠ 5)) (push L R.ua (L.symm R.vc) hu hv.symm (J.ne (by decide : (2 : Fin 12) ≠ 4)) o0)))
        · exact lt_asymm (push L (L.symm R.eb) R.fw hf.symm (he.trans hw.symm) (J.ne (by decide : (5 : Fin 12) ≠ 7)) (push L R.ub (L.symm R.fc) hu hf.symm (J.ne (by decide : (1 : Fin 12) ≠ 8)) o0))
            (push L (L.symm R.wa) (L.symm R.ev) hv.symm (hw.trans he.symm) (J.ne (by decide : (7 : Fin 12) ≠ 5)) (push L R.ua (L.symm R.vc) hu hv.symm (J.ne (by decide : (2 : Fin 12) ≠ 4)) o0))
  · have z : L.t (q 10) = L.t (q 1) ∨ L.t (q 10) = D := by
      have z₁ := L.proper R.da
      have z₂ := L.proper R.du
      rw [hu] at z₂
      rcases P 10 with H|H|H|H
      · exact False.elim (z₁ H)
      · exact Or.inl H
      · exact False.elim (z₂ H)
      · exact Or.inr H
    rcases z with hd | hd
    · have z : L.t (q 5) = L.t (q 3) ∨ L.t (q 5) = D := by
        have z₁ := L.proper R.eb
        have z₂ := L.proper R.ev
        rw [hv] at z₂
        rcases P 5 with H|H|H|H
        · exact False.elim (z₂ H)
        · exact False.elim (z₁ H)
        · exact Or.inl H
        · exact Or.inr H
      rcases z with he | he
      · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
          have z₁ := L.proper R.fc
          have z₂ := L.proper R.fw
          rw [hw] at z₂
          rcases P 8 with H|H|H|H
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₁ H)
          · exact False.elim (z₂ H)
        rcases z with hf | hf
        · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
            have z₁ := L.proper R.iw
            have z₂ := L.proper R.edgeIf
            rw [hw] at z₁
            rw [hf] at z₂
            rcases P 9 with H|H|H|H
            · exact False.elim (z₂ H)
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₁ H)
          rcases z with hi | hi
          · exact lt_asymm (push L R.edgeIf (L.symm R.vb) hi (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.edgeIf) (L.symm R.ba) hf hi (J.ne (by decide : (9 : Fin 12) ≠ 1)) (push L (L.symm R.fc) R.ua hu.symm hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o0)))
              (push L R.ev (L.symm R.fc) he (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L (L.symm R.ev) (L.symm R.ca) hv he (J.ne (by decide : (5 : Fin 12) ≠ 3)) (push L (L.symm R.vc) R.ua hu.symm hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) o0)))
          · exact lt_asymm (push L R.edgeIf (L.symm R.vc) hi (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.edgeIf) (L.symm R.ca) hf hi (J.ne (by decide : (9 : Fin 12) ≠ 3)) (push L (L.symm R.fc) R.ua hu.symm hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o0)))
              (push L R.ev (L.symm R.fc) he (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L (L.symm R.ev) (L.symm R.ca) hv he (J.ne (by decide : (5 : Fin 12) ≠ 3)) (push L (L.symm R.vc) R.ua hu.symm hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) o0)))
        · exact lt_asymm (push L R.fc (L.symm R.eb) hf he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) (push L (L.symm R.fc) R.ub hu.symm hf (J.ne (by decide : (8 : Fin 12) ≠ 1)) o0))
            (push L (L.symm R.ev) (L.symm R.ca) hv he (J.ne (by decide : (5 : Fin 12) ≠ 3)) (push L (L.symm R.vc) R.ua hu.symm hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) o0))
      · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
          have z₁ := L.proper R.fc
          have z₂ := L.proper R.fw
          rw [hw] at z₂
          rcases P 8 with H|H|H|H
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₁ H)
          · exact False.elim (z₂ H)
        rcases z with hf | hf
        · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
            have z₁ := L.proper R.iw
            have z₂ := L.proper R.edgeIf
            rw [hw] at z₁
            rw [hf] at z₂
            rcases P 9 with H|H|H|H
            · exact False.elim (z₂ H)
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₁ H)
          rcases z with hi | hi
          · exact lt_asymm (push L R.eb (L.symm R.iw) (he.trans hw.symm) hi.symm (J.ne (by decide : (1 : Fin 12) ≠ 9)) (push L (L.symm R.ev) (L.symm R.wa) hv (he.trans hw.symm) (J.ne (by decide : (5 : Fin 12) ≠ 7)) (push L (L.symm R.vc) R.ua hu.symm hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) o0)))
              (push L (L.symm R.edgeIf) (L.symm R.ba) hf hi (J.ne (by decide : (9 : Fin 12) ≠ 1)) (push L (L.symm R.fc) R.ua hu.symm hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o0))
          · exact lt_asymm (push L R.edgeIf (L.symm R.vc) hi (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.edgeIf) (L.symm R.ca) hf hi (J.ne (by decide : (9 : Fin 12) ≠ 3)) (push L (L.symm R.fc) R.ua hu.symm hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o0)))
              (push L R.ev (L.symm R.fw) (he.trans hw.symm) (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L (L.symm R.ev) (L.symm R.wa) hv (he.trans hw.symm) (J.ne (by decide : (5 : Fin 12) ≠ 7)) (push L (L.symm R.vc) R.ua hu.symm hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) o0)))
        · exact lt_asymm (push L R.fw (L.symm R.eb) hf (hw.trans he.symm) (J.ne (by decide : (7 : Fin 12) ≠ 5)) (push L (L.symm R.fc) R.ub hu.symm hf (J.ne (by decide : (8 : Fin 12) ≠ 1)) o0))
            (push L (L.symm R.ev) (L.symm R.wa) hv (he.trans hw.symm) (J.ne (by decide : (5 : Fin 12) ≠ 7)) (push L (L.symm R.vc) R.ua hu.symm hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) o0))
    · have z : L.t (q 5) = L.t (q 3) ∨ L.t (q 5) = D := by
        have z₁ := L.proper R.eb
        have z₂ := L.proper R.ev
        rw [hv] at z₂
        rcases P 5 with H|H|H|H
        · exact False.elim (z₂ H)
        · exact False.elim (z₁ H)
        · exact Or.inl H
        · exact Or.inr H
      rcases z with he | he
      · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
          have z₁ := L.proper R.fc
          have z₂ := L.proper R.fw
          rw [hw] at z₂
          rcases P 8 with H|H|H|H
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₁ H)
          · exact False.elim (z₂ H)
        rcases z with hf | hf
        · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
            have z₁ := L.proper R.iw
            have z₂ := L.proper R.edgeIf
            rw [hw] at z₁
            rw [hf] at z₂
            rcases P 9 with H|H|H|H
            · exact False.elim (z₂ H)
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₁ H)
          rcases z with hi | hi
          · exact lt_asymm (push L R.edgeIf (L.symm R.vb) hi (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.edgeIf) (L.symm R.ba) hf hi (J.ne (by decide : (9 : Fin 12) ≠ 1)) (push L (L.symm R.fc) R.ua hu.symm hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o0)))
              (push L R.ev (L.symm R.fc) he (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L (L.symm R.ev) (L.symm R.ca) hv he (J.ne (by decide : (5 : Fin 12) ≠ 3)) (push L (L.symm R.vc) R.ua hu.symm hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) o0)))
          · exact lt_asymm (push L R.edgeIf (L.symm R.vc) hi (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.edgeIf) (L.symm R.ca) hf hi (J.ne (by decide : (9 : Fin 12) ≠ 3)) (push L (L.symm R.fc) R.ua hu.symm hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o0)))
              (push L R.ev (L.symm R.fc) he (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L (L.symm R.ev) (L.symm R.ca) hv he (J.ne (by decide : (5 : Fin 12) ≠ 3)) (push L (L.symm R.vc) R.ua hu.symm hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) o0)))
        · exact lt_asymm (push L R.fc (L.symm R.eb) hf he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) (push L (L.symm R.fc) R.ub hu.symm hf (J.ne (by decide : (8 : Fin 12) ≠ 1)) o0))
            (push L (L.symm R.ev) (L.symm R.ca) hv he (J.ne (by decide : (5 : Fin 12) ≠ 3)) (push L (L.symm R.vc) R.ua hu.symm hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) o0))
      · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
          have z₁ := L.proper R.fc
          have z₂ := L.proper R.fw
          rw [hw] at z₂
          rcases P 8 with H|H|H|H
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₁ H)
          · exact False.elim (z₂ H)
        rcases z with hf | hf
        · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
            have z₁ := L.proper R.iw
            have z₂ := L.proper R.edgeIf
            rw [hw] at z₁
            rw [hf] at z₂
            rcases P 9 with H|H|H|H
            · exact False.elim (z₂ H)
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₁ H)
          rcases z with hi | hi
          · exact lt_asymm (push L R.eb (L.symm R.iw) (he.trans hw.symm) hi.symm (J.ne (by decide : (1 : Fin 12) ≠ 9)) (push L (L.symm R.ev) (L.symm R.wa) hv (he.trans hw.symm) (J.ne (by decide : (5 : Fin 12) ≠ 7)) (push L (L.symm R.vc) R.ua hu.symm hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) o0)))
              (push L (L.symm R.edgeIf) (L.symm R.ba) hf hi (J.ne (by decide : (9 : Fin 12) ≠ 1)) (push L (L.symm R.fc) R.ua hu.symm hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o0))
          · exact lt_asymm (push L R.edgeIf (L.symm R.vc) hi (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.edgeIf) (L.symm R.ca) hf hi (J.ne (by decide : (9 : Fin 12) ≠ 3)) (push L (L.symm R.fc) R.ua hu.symm hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o0)))
              (push L R.ev (L.symm R.fw) (he.trans hw.symm) (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L (L.symm R.ev) (L.symm R.wa) hv (he.trans hw.symm) (J.ne (by decide : (5 : Fin 12) ≠ 7)) (push L (L.symm R.vc) R.ua hu.symm hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) o0)))
        · exact lt_asymm (push L R.fw (L.symm R.eb) hf (hw.trans he.symm) (J.ne (by decide : (7 : Fin 12) ≠ 5)) (push L (L.symm R.fc) R.ub hu.symm hf (J.ne (by decide : (8 : Fin 12) ≠ 1)) o0))
            (push L (L.symm R.ev) (L.symm R.wa) hv (he.trans hw.symm) (J.ne (by decide : (5 : Fin 12) ≠ 7)) (push L (L.symm R.vc) R.ua hu.symm hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) o0))

set_option maxHeartbeats 1700000 in
lemma partcDb {q : Fin 12 → ℕ} (R : Rose L q) (J : Function.Injective q)
    (D : Fin 8) (P : ∀ i, L.t (q i) = L.t (q 2) ∨ L.t (q i) = L.t (q 1) ∨ L.t (q i) = L.t (q 3) ∨ L.t (q i) = D)
    (hu : L.t (q 0) = L.t (q 3)) (hv : L.t (q 4) = D) (hw : L.t (q 7) = L.t (q 1)) : False := by
  rcases cmp L hw (J.ne (by decide : (7 : Fin 12) ≠ 1)) with o0 | o0
  · have z : L.t (q 10) = L.t (q 1) ∨ L.t (q 10) = D := by
      have z₁ := L.proper R.da
      have z₂ := L.proper R.du
      rw [hu] at z₂
      rcases P 10 with H|H|H|H
      · exact False.elim (z₁ H)
      · exact Or.inl H
      · exact False.elim (z₂ H)
      · exact Or.inr H
    rcases z with hd | hd
    · have z : L.t (q 5) = L.t (q 2) ∨ L.t (q 5) = L.t (q 3) := by
        have z₁ := L.proper R.eb
        have z₂ := L.proper R.ev
        rw [hv] at z₂
        rcases P 5 with H|H|H|H
        · exact Or.inl H
        · exact False.elim (z₁ H)
        · exact Or.inr H
        · exact False.elim (z₂ H)
      rcases z with he | he
      · exact lt_asymm (push L (L.symm R.da) R.eb he.symm hd (J.ne (by decide : (10 : Fin 12) ≠ 1)) (push L R.wa (L.symm R.eb) hw he.symm (J.ne (by decide : (2 : Fin 12) ≠ 5)) o0))
          (push L R.cb (L.symm R.du) hu.symm hd.symm (J.ne (by decide : (1 : Fin 12) ≠ 10)) (push L R.wc (L.symm R.ub) hw hu.symm (J.ne (by decide : (3 : Fin 12) ≠ 0)) o0))
      · have z : L.t (q 6) = L.t (q 2) ∨ L.t (q 6) = L.t (q 1) := by
          have z₁ := L.proper R.hv
          have z₂ := L.proper R.he
          rw [hv] at z₁
          rw [he] at z₂
          rcases P 6 with H|H|H|H
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₂ H)
          · exact False.elim (z₁ H)
        rcases z with hh | hh
        · exact lt_asymm (push L (L.symm R.ua) R.he hh.symm (hu.trans he.symm) (J.ne (by decide : (0 : Fin 12) ≠ 5)) (push L R.ca (L.symm R.he) he.symm hh.symm (J.ne (by decide : (2 : Fin 12) ≠ 6)) (push L R.wc (L.symm R.eb) hw he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) o0)))
            (push L (L.symm R.eb) R.du hd.symm (he.trans hu.symm) (J.ne (by decide : (5 : Fin 12) ≠ 0)) (push L R.cb (L.symm R.du) hu.symm hd.symm (J.ne (by decide : (1 : Fin 12) ≠ 10)) (push L R.wc (L.symm R.ub) hw hu.symm (J.ne (by decide : (3 : Fin 12) ≠ 0)) o0)))
        · exact lt_asymm (push L (L.symm R.ub) R.he hh.symm (hu.trans he.symm) (J.ne (by decide : (0 : Fin 12) ≠ 5)) (push L R.cb (L.symm R.he) he.symm hh.symm (J.ne (by decide : (1 : Fin 12) ≠ 6)) (push L R.wc (L.symm R.eb) hw he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) o0)))
            (push L (L.symm R.eb) R.du hd.symm (he.trans hu.symm) (J.ne (by decide : (5 : Fin 12) ≠ 0)) (push L R.cb (L.symm R.du) hu.symm hd.symm (J.ne (by decide : (1 : Fin 12) ≠ 10)) (push L R.wc (L.symm R.ub) hw hu.symm (J.ne (by decide : (3 : Fin 12) ≠ 0)) o0)))
    · have z : L.t (q 5) = L.t (q 2) ∨ L.t (q 5) = L.t (q 3) := by
        have z₁ := L.proper R.eb
        have z₂ := L.proper R.ev
        rw [hv] at z₂
        rcases P 5 with H|H|H|H
        · exact Or.inl H
        · exact False.elim (z₁ H)
        · exact Or.inr H
        · exact False.elim (z₂ H)
      rcases z with he | he
      · exact lt_asymm (push L (L.symm R.da) R.ev he.symm (hd.trans hv.symm) (J.ne (by decide : (10 : Fin 12) ≠ 4)) (push L R.wa (L.symm R.eb) hw he.symm (J.ne (by decide : (2 : Fin 12) ≠ 5)) o0))
          (push L (L.symm R.vc) (L.symm R.du) hu.symm (hv.trans hd.symm) (J.ne (by decide : (4 : Fin 12) ≠ 10)) (push L R.wc (L.symm R.ub) hw hu.symm (J.ne (by decide : (3 : Fin 12) ≠ 0)) o0))
      · have z : L.t (q 6) = L.t (q 2) ∨ L.t (q 6) = L.t (q 1) := by
          have z₁ := L.proper R.hv
          have z₂ := L.proper R.he
          rw [hv] at z₁
          rw [he] at z₂
          rcases P 6 with H|H|H|H
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₂ H)
          · exact False.elim (z₁ H)
        rcases z with hh | hh
        · exact lt_asymm (push L (L.symm R.hv) R.da (hv.trans hd.symm) hh (J.ne (by decide : (6 : Fin 12) ≠ 2)) (push L (L.symm R.vc) (L.symm R.du) hu.symm (hv.trans hd.symm) (J.ne (by decide : (4 : Fin 12) ≠ 10)) (push L R.wc (L.symm R.ub) hw hu.symm (J.ne (by decide : (3 : Fin 12) ≠ 0)) o0)))
            (push L R.ca (L.symm R.he) he.symm hh.symm (J.ne (by decide : (2 : Fin 12) ≠ 6)) (push L R.wc (L.symm R.eb) hw he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) o0))
        · exact lt_asymm (push L (L.symm R.ub) R.he hh.symm (hu.trans he.symm) (J.ne (by decide : (0 : Fin 12) ≠ 5)) (push L R.cb (L.symm R.he) he.symm hh.symm (J.ne (by decide : (1 : Fin 12) ≠ 6)) (push L R.wc (L.symm R.eb) hw he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) o0)))
            (push L (L.symm R.ev) R.du (hv.trans hd.symm) (he.trans hu.symm) (J.ne (by decide : (5 : Fin 12) ≠ 0)) (push L (L.symm R.vc) (L.symm R.du) hu.symm (hv.trans hd.symm) (J.ne (by decide : (4 : Fin 12) ≠ 10)) (push L R.wc (L.symm R.ub) hw hu.symm (J.ne (by decide : (3 : Fin 12) ≠ 0)) o0)))
  · have z : L.t (q 10) = L.t (q 1) ∨ L.t (q 10) = D := by
      have z₁ := L.proper R.da
      have z₂ := L.proper R.du
      rw [hu] at z₂
      rcases P 10 with H|H|H|H
      · exact False.elim (z₁ H)
      · exact Or.inl H
      · exact False.elim (z₂ H)
      · exact Or.inr H
    rcases z with hd | hd
    · have z : L.t (q 5) = L.t (q 2) ∨ L.t (q 5) = L.t (q 3) := by
        have z₁ := L.proper R.eb
        have z₂ := L.proper R.ev
        rw [hv] at z₂
        rcases P 5 with H|H|H|H
        · exact Or.inl H
        · exact False.elim (z₁ H)
        · exact Or.inr H
        · exact False.elim (z₂ H)
      rcases z with he | he
      · exact lt_asymm (push L R.eb (L.symm R.da) he hd.symm (J.ne (by decide : (1 : Fin 12) ≠ 10)) (push L (L.symm R.eb) R.wa hw.symm he (J.ne (by decide : (5 : Fin 12) ≠ 2)) o0))
          (push L (L.symm R.du) R.cb hu hd (J.ne (by decide : (10 : Fin 12) ≠ 1)) (push L (L.symm R.ub) R.wc hw.symm hu (J.ne (by decide : (0 : Fin 12) ≠ 3)) o0))
      · have z : L.t (q 6) = L.t (q 2) ∨ L.t (q 6) = L.t (q 1) := by
          have z₁ := L.proper R.hv
          have z₂ := L.proper R.he
          rw [hv] at z₁
          rw [he] at z₂
          rcases P 6 with H|H|H|H
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₂ H)
          · exact False.elim (z₁ H)
        rcases z with hh | hh
        · exact lt_asymm (push L R.he (L.symm R.ua) hh (he.trans hu.symm) (J.ne (by decide : (5 : Fin 12) ≠ 0)) (push L (L.symm R.he) R.ca he hh (J.ne (by decide : (6 : Fin 12) ≠ 2)) (push L (L.symm R.eb) R.wc hw.symm he (J.ne (by decide : (5 : Fin 12) ≠ 3)) o0)))
            (push L R.du (L.symm R.eb) hd (hu.trans he.symm) (J.ne (by decide : (0 : Fin 12) ≠ 5)) (push L (L.symm R.du) R.cb hu hd (J.ne (by decide : (10 : Fin 12) ≠ 1)) (push L (L.symm R.ub) R.wc hw.symm hu (J.ne (by decide : (0 : Fin 12) ≠ 3)) o0)))
        · exact lt_asymm (push L R.he (L.symm R.ub) hh (he.trans hu.symm) (J.ne (by decide : (5 : Fin 12) ≠ 0)) (push L (L.symm R.he) R.cb he hh (J.ne (by decide : (6 : Fin 12) ≠ 1)) (push L (L.symm R.eb) R.wc hw.symm he (J.ne (by decide : (5 : Fin 12) ≠ 3)) o0)))
            (push L R.du (L.symm R.eb) hd (hu.trans he.symm) (J.ne (by decide : (0 : Fin 12) ≠ 5)) (push L (L.symm R.du) R.cb hu hd (J.ne (by decide : (10 : Fin 12) ≠ 1)) (push L (L.symm R.ub) R.wc hw.symm hu (J.ne (by decide : (0 : Fin 12) ≠ 3)) o0)))
    · have z : L.t (q 5) = L.t (q 2) ∨ L.t (q 5) = L.t (q 3) := by
        have z₁ := L.proper R.eb
        have z₂ := L.proper R.ev
        rw [hv] at z₂
        rcases P 5 with H|H|H|H
        · exact Or.inl H
        · exact False.elim (z₁ H)
        · exact Or.inr H
        · exact False.elim (z₂ H)
      rcases z with he | he
      · exact lt_asymm (push L R.ev (L.symm R.da) he (hv.trans hd.symm) (J.ne (by decide : (4 : Fin 12) ≠ 10)) (push L (L.symm R.eb) R.wa hw.symm he (J.ne (by decide : (5 : Fin 12) ≠ 2)) o0))
          (push L (L.symm R.du) (L.symm R.vc) hu (hd.trans hv.symm) (J.ne (by decide : (10 : Fin 12) ≠ 4)) (push L (L.symm R.ub) R.wc hw.symm hu (J.ne (by decide : (0 : Fin 12) ≠ 3)) o0))
      · have z : L.t (q 6) = L.t (q 2) ∨ L.t (q 6) = L.t (q 1) := by
          have z₁ := L.proper R.hv
          have z₂ := L.proper R.he
          rw [hv] at z₁
          rw [he] at z₂
          rcases P 6 with H|H|H|H
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₂ H)
          · exact False.elim (z₁ H)
        rcases z with hh | hh
        · exact lt_asymm (push L R.da (L.symm R.hv) (hd.trans hv.symm) hh.symm (J.ne (by decide : (2 : Fin 12) ≠ 6)) (push L (L.symm R.du) (L.symm R.vc) hu (hd.trans hv.symm) (J.ne (by decide : (10 : Fin 12) ≠ 4)) (push L (L.symm R.ub) R.wc hw.symm hu (J.ne (by decide : (0 : Fin 12) ≠ 3)) o0)))
            (push L (L.symm R.he) R.ca he hh (J.ne (by decide : (6 : Fin 12) ≠ 2)) (push L (L.symm R.eb) R.wc hw.symm he (J.ne (by decide : (5 : Fin 12) ≠ 3)) o0))
        · exact lt_asymm (push L R.he (L.symm R.ub) hh (he.trans hu.symm) (J.ne (by decide : (5 : Fin 12) ≠ 0)) (push L (L.symm R.he) R.cb he hh (J.ne (by decide : (6 : Fin 12) ≠ 1)) (push L (L.symm R.eb) R.wc hw.symm he (J.ne (by decide : (5 : Fin 12) ≠ 3)) o0)))
            (push L R.du (L.symm R.ev) (hd.trans hv.symm) (hu.trans he.symm) (J.ne (by decide : (0 : Fin 12) ≠ 5)) (push L (L.symm R.du) (L.symm R.vc) hu (hd.trans hv.symm) (J.ne (by decide : (10 : Fin 12) ≠ 4)) (push L (L.symm R.ub) R.wc hw.symm hu (J.ne (by decide : (0 : Fin 12) ≠ 3)) o0)))

set_option maxHeartbeats 1700000 in
lemma partcDD {q : Fin 12 → ℕ} (R : Rose L q) (J : Function.Injective q)
    (D : Fin 8) (P : ∀ i, L.t (q i) = L.t (q 2) ∨ L.t (q i) = L.t (q 1) ∨ L.t (q i) = L.t (q 3) ∨ L.t (q i) = D)
    (hu : L.t (q 0) = L.t (q 3)) (hv : L.t (q 4) = D) (hw : L.t (q 7) = D) : False := by
  rcases cmp L hu (J.ne (by decide : (0 : Fin 12) ≠ 3)) with o0 | o0
  · rcases cmp L (hv.trans hw.symm) (J.ne (by decide : (4 : Fin 12) ≠ 7)) with o1 | o1
    · have z : L.t (q 10) = L.t (q 1) ∨ L.t (q 10) = D := by
        have z₁ := L.proper R.da
        have z₂ := L.proper R.du
        rw [hu] at z₂
        rcases P 10 with H|H|H|H
        · exact False.elim (z₁ H)
        · exact Or.inl H
        · exact False.elim (z₂ H)
        · exact Or.inr H
      rcases z with hd | hd
      · have z : L.t (q 5) = L.t (q 2) ∨ L.t (q 5) = L.t (q 3) := by
          have z₁ := L.proper R.eb
          have z₂ := L.proper R.ev
          rw [hv] at z₂
          rcases P 5 with H|H|H|H
          · exact Or.inl H
          · exact False.elim (z₁ H)
          · exact Or.inr H
          · exact False.elim (z₂ H)
        rcases z with he | he
        · exact lt_asymm (push L R.da (L.symm R.eb) hd he.symm (J.ne (by decide : (2 : Fin 12) ≠ 5)) (push L (L.symm R.du) R.cb hu hd (J.ne (by decide : (10 : Fin 12) ≠ 1)) o0))
            (push L (L.symm R.ev) R.wa (hv.trans hw.symm) he (J.ne (by decide : (5 : Fin 12) ≠ 2)) o1)
        · have z : L.t (q 6) = L.t (q 2) ∨ L.t (q 6) = L.t (q 1) := by
            have z₁ := L.proper R.hv
            have z₂ := L.proper R.he
            rw [hv] at z₁
            rw [he] at z₂
            rcases P 6 with H|H|H|H
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₂ H)
            · exact False.elim (z₁ H)
          rcases z with hh | hh
          · exact lt_asymm (push L R.he (L.symm R.ua) hh (he.trans hu.symm) (J.ne (by decide : (5 : Fin 12) ≠ 0)) (push L (L.symm R.hv) R.wa (hv.trans hw.symm) hh (J.ne (by decide : (6 : Fin 12) ≠ 2)) o1))
              (push L R.du (L.symm R.eb) hd (hu.trans he.symm) (J.ne (by decide : (0 : Fin 12) ≠ 5)) (push L (L.symm R.du) R.cb hu hd (J.ne (by decide : (10 : Fin 12) ≠ 1)) o0))
          · exact lt_asymm (push L R.ub (L.symm R.he) (hu.trans he.symm) hh.symm (J.ne (by decide : (1 : Fin 12) ≠ 6)) (push L R.du (L.symm R.eb) hd (hu.trans he.symm) (J.ne (by decide : (0 : Fin 12) ≠ 5)) (push L (L.symm R.du) R.cb hu hd (J.ne (by decide : (10 : Fin 12) ≠ 1)) o0)))
              (push L (L.symm R.he) R.cb he hh (J.ne (by decide : (6 : Fin 12) ≠ 1)) (push L (L.symm R.ev) R.wc (hv.trans hw.symm) he (J.ne (by decide : (5 : Fin 12) ≠ 3)) o1))
      · have z : L.t (q 5) = L.t (q 2) ∨ L.t (q 5) = L.t (q 3) := by
          have z₁ := L.proper R.eb
          have z₂ := L.proper R.ev
          rw [hv] at z₂
          rcases P 5 with H|H|H|H
          · exact Or.inl H
          · exact False.elim (z₁ H)
          · exact Or.inr H
          · exact False.elim (z₂ H)
        rcases z with he | he
        · exact lt_asymm (push L R.da (L.symm R.ev) (hd.trans hv.symm) he.symm (J.ne (by decide : (2 : Fin 12) ≠ 5)) (push L (L.symm R.du) (L.symm R.vc) hu (hd.trans hv.symm) (J.ne (by decide : (10 : Fin 12) ≠ 4)) o0))
            (push L (L.symm R.ev) R.wa (hv.trans hw.symm) he (J.ne (by decide : (5 : Fin 12) ≠ 2)) o1)
        · have z : L.t (q 6) = L.t (q 2) ∨ L.t (q 6) = L.t (q 1) := by
            have z₁ := L.proper R.hv
            have z₂ := L.proper R.he
            rw [hv] at z₁
            rw [he] at z₂
            rcases P 6 with H|H|H|H
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₂ H)
            · exact False.elim (z₁ H)
          rcases z with hh | hh
          · exact lt_asymm (push L R.da (L.symm R.hv) (hd.trans hv.symm) hh.symm (J.ne (by decide : (2 : Fin 12) ≠ 6)) (push L (L.symm R.du) (L.symm R.vc) hu (hd.trans hv.symm) (J.ne (by decide : (10 : Fin 12) ≠ 4)) o0))
              (push L (L.symm R.hv) R.wa (hv.trans hw.symm) hh (J.ne (by decide : (6 : Fin 12) ≠ 2)) o1)
          · exact lt_asymm (push L R.ub (L.symm R.he) (hu.trans he.symm) hh.symm (J.ne (by decide : (1 : Fin 12) ≠ 6)) (push L R.du (L.symm R.ev) (hd.trans hv.symm) (hu.trans he.symm) (J.ne (by decide : (0 : Fin 12) ≠ 5)) (push L (L.symm R.du) (L.symm R.vc) hu (hd.trans hv.symm) (J.ne (by decide : (10 : Fin 12) ≠ 4)) o0)))
              (push L (L.symm R.he) R.cb he hh (J.ne (by decide : (6 : Fin 12) ≠ 1)) (push L (L.symm R.ev) R.wc (hv.trans hw.symm) he (J.ne (by decide : (5 : Fin 12) ≠ 3)) o1))
    · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
        have z₁ := L.proper R.fc
        have z₂ := L.proper R.fw
        rw [hw] at z₂
        rcases P 8 with H|H|H|H
        · exact Or.inl H
        · exact Or.inr H
        · exact False.elim (z₁ H)
        · exact False.elim (z₂ H)
      rcases z with hf | hf
      · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
          have z₁ := L.proper R.iw
          have z₂ := L.proper R.edgeIf
          rw [hw] at z₁
          rw [hf] at z₂
          rcases P 9 with H|H|H|H
          · exact False.elim (z₂ H)
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₁ H)
        rcases z with hi | hi
        · exact lt_asymm (push L (L.symm R.ba) (L.symm R.edgeIf) hf.symm hi.symm (J.ne (by decide : (1 : Fin 12) ≠ 9)) (push L R.ua (L.symm R.fc) hu hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o0))
            (push L (L.symm R.iw) R.vb (hw.trans hv.symm) hi (J.ne (by decide : (9 : Fin 12) ≠ 1)) o1)
        · exact lt_asymm (push L (L.symm R.ca) (L.symm R.edgeIf) hf.symm hi.symm (J.ne (by decide : (3 : Fin 12) ≠ 9)) (push L R.ua (L.symm R.fc) hu hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o0))
            (push L (L.symm R.iw) R.vc (hw.trans hv.symm) hi (J.ne (by decide : (9 : Fin 12) ≠ 3)) o1)
      · exact lt_asymm (push L (L.symm R.fw) R.vb (hw.trans hv.symm) hf (J.ne (by decide : (8 : Fin 12) ≠ 1)) o1)
          (push L R.ub (L.symm R.fc) hu hf.symm (J.ne (by decide : (1 : Fin 12) ≠ 8)) o0)
  · rcases cmp L (hv.trans hw.symm) (J.ne (by decide : (4 : Fin 12) ≠ 7)) with o1 | o1
    · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
        have z₁ := L.proper R.fc
        have z₂ := L.proper R.fw
        rw [hw] at z₂
        rcases P 8 with H|H|H|H
        · exact Or.inl H
        · exact Or.inr H
        · exact False.elim (z₁ H)
        · exact False.elim (z₂ H)
      rcases z with hf | hf
      · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
          have z₁ := L.proper R.iw
          have z₂ := L.proper R.edgeIf
          rw [hw] at z₁
          rw [hf] at z₂
          rcases P 9 with H|H|H|H
          · exact False.elim (z₂ H)
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₁ H)
        rcases z with hi | hi
        · exact lt_asymm (push L (L.symm R.edgeIf) (L.symm R.ba) hf hi (J.ne (by decide : (9 : Fin 12) ≠ 1)) (push L (L.symm R.fc) R.ua hu.symm hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o0))
            (push L R.vb (L.symm R.iw) (hv.trans hw.symm) hi.symm (J.ne (by decide : (1 : Fin 12) ≠ 9)) o1)
        · exact lt_asymm (push L (L.symm R.edgeIf) (L.symm R.ca) hf hi (J.ne (by decide : (9 : Fin 12) ≠ 3)) (push L (L.symm R.fc) R.ua hu.symm hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o0))
            (push L R.vc (L.symm R.iw) (hv.trans hw.symm) hi.symm (J.ne (by decide : (3 : Fin 12) ≠ 9)) o1)
      · exact lt_asymm (push L R.vb (L.symm R.fw) (hv.trans hw.symm) hf.symm (J.ne (by decide : (1 : Fin 12) ≠ 8)) o1)
          (push L (L.symm R.fc) R.ub hu.symm hf (J.ne (by decide : (8 : Fin 12) ≠ 1)) o0)
    · have z : L.t (q 10) = L.t (q 1) ∨ L.t (q 10) = D := by
        have z₁ := L.proper R.da
        have z₂ := L.proper R.du
        rw [hu] at z₂
        rcases P 10 with H|H|H|H
        · exact False.elim (z₁ H)
        · exact Or.inl H
        · exact False.elim (z₂ H)
        · exact Or.inr H
      rcases z with hd | hd
      · have z : L.t (q 5) = L.t (q 2) ∨ L.t (q 5) = L.t (q 3) := by
          have z₁ := L.proper R.eb
          have z₂ := L.proper R.ev
          rw [hv] at z₂
          rcases P 5 with H|H|H|H
          · exact Or.inl H
          · exact False.elim (z₁ H)
          · exact Or.inr H
          · exact False.elim (z₂ H)
        rcases z with he | he
        · exact lt_asymm (push L (L.symm R.eb) R.da hd.symm he (J.ne (by decide : (5 : Fin 12) ≠ 2)) (push L R.cb (L.symm R.du) hu.symm hd.symm (J.ne (by decide : (1 : Fin 12) ≠ 10)) o0))
            (push L R.wa (L.symm R.ev) (hw.trans hv.symm) he.symm (J.ne (by decide : (2 : Fin 12) ≠ 5)) o1)
        · have z : L.t (q 6) = L.t (q 2) ∨ L.t (q 6) = L.t (q 1) := by
            have z₁ := L.proper R.hv
            have z₂ := L.proper R.he
            rw [hv] at z₁
            rw [he] at z₂
            rcases P 6 with H|H|H|H
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₂ H)
            · exact False.elim (z₁ H)
          rcases z with hh | hh
          · exact lt_asymm (push L (L.symm R.ua) R.he hh.symm (hu.trans he.symm) (J.ne (by decide : (0 : Fin 12) ≠ 5)) (push L R.wa (L.symm R.hv) (hw.trans hv.symm) hh.symm (J.ne (by decide : (2 : Fin 12) ≠ 6)) o1))
              (push L (L.symm R.eb) R.du hd.symm (he.trans hu.symm) (J.ne (by decide : (5 : Fin 12) ≠ 0)) (push L R.cb (L.symm R.du) hu.symm hd.symm (J.ne (by decide : (1 : Fin 12) ≠ 10)) o0))
          · exact lt_asymm (push L (L.symm R.he) R.ub (he.trans hu.symm) hh (J.ne (by decide : (6 : Fin 12) ≠ 1)) (push L (L.symm R.eb) R.du hd.symm (he.trans hu.symm) (J.ne (by decide : (5 : Fin 12) ≠ 0)) (push L R.cb (L.symm R.du) hu.symm hd.symm (J.ne (by decide : (1 : Fin 12) ≠ 10)) o0)))
              (push L R.cb (L.symm R.he) he.symm hh.symm (J.ne (by decide : (1 : Fin 12) ≠ 6)) (push L R.wc (L.symm R.ev) (hw.trans hv.symm) he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) o1))
      · have z : L.t (q 5) = L.t (q 2) ∨ L.t (q 5) = L.t (q 3) := by
          have z₁ := L.proper R.eb
          have z₂ := L.proper R.ev
          rw [hv] at z₂
          rcases P 5 with H|H|H|H
          · exact Or.inl H
          · exact False.elim (z₁ H)
          · exact Or.inr H
          · exact False.elim (z₂ H)
        rcases z with he | he
        · exact lt_asymm (push L (L.symm R.ev) R.da (hv.trans hd.symm) he (J.ne (by decide : (5 : Fin 12) ≠ 2)) (push L (L.symm R.vc) (L.symm R.du) hu.symm (hv.trans hd.symm) (J.ne (by decide : (4 : Fin 12) ≠ 10)) o0))
            (push L R.wa (L.symm R.ev) (hw.trans hv.symm) he.symm (J.ne (by decide : (2 : Fin 12) ≠ 5)) o1)
        · have z : L.t (q 6) = L.t (q 2) ∨ L.t (q 6) = L.t (q 1) := by
            have z₁ := L.proper R.hv
            have z₂ := L.proper R.he
            rw [hv] at z₁
            rw [he] at z₂
            rcases P 6 with H|H|H|H
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₂ H)
            · exact False.elim (z₁ H)
          rcases z with hh | hh
          · exact lt_asymm (push L (L.symm R.hv) R.da (hv.trans hd.symm) hh (J.ne (by decide : (6 : Fin 12) ≠ 2)) (push L (L.symm R.vc) (L.symm R.du) hu.symm (hv.trans hd.symm) (J.ne (by decide : (4 : Fin 12) ≠ 10)) o0))
              (push L R.wa (L.symm R.hv) (hw.trans hv.symm) hh.symm (J.ne (by decide : (2 : Fin 12) ≠ 6)) o1)
          · exact lt_asymm (push L (L.symm R.he) R.ub (he.trans hu.symm) hh (J.ne (by decide : (6 : Fin 12) ≠ 1)) (push L (L.symm R.ev) R.du (hv.trans hd.symm) (he.trans hu.symm) (J.ne (by decide : (5 : Fin 12) ≠ 0)) (push L (L.symm R.vc) (L.symm R.du) hu.symm (hv.trans hd.symm) (J.ne (by decide : (4 : Fin 12) ≠ 10)) o0)))
              (push L R.cb (L.symm R.he) he.symm hh.symm (J.ne (by decide : (1 : Fin 12) ≠ 6)) (push L R.wc (L.symm R.ev) (hw.trans hv.symm) he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) o1))

set_option maxHeartbeats 1700000 in
lemma partDab {q : Fin 12 → ℕ} (R : Rose L q) (J : Function.Injective q)
    (D : Fin 8) (P : ∀ i, L.t (q i) = L.t (q 2) ∨ L.t (q i) = L.t (q 1) ∨ L.t (q i) = L.t (q 3) ∨ L.t (q i) = D)
    (hu : L.t (q 0) = D) (hv : L.t (q 4) = L.t (q 2)) (hw : L.t (q 7) = L.t (q 1)) : False := by
  rcases cmp L hw (J.ne (by decide : (7 : Fin 12) ≠ 1)) with o0 | o0
  · have z : L.t (q 10) = L.t (q 1) ∨ L.t (q 10) = L.t (q 3) := by
      have z₁ := L.proper R.da
      have z₂ := L.proper R.du
      rw [hu] at z₂
      rcases P 10 with H|H|H|H
      · exact False.elim (z₁ H)
      · exact Or.inl H
      · exact Or.inr H
      · exact False.elim (z₂ H)
    rcases z with hd | hd
    · rcases cmp L (hd.trans hw.symm) (J.ne (by decide : (10 : Fin 12) ≠ 7)) with o1 | o1
      · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = D := by
          have z₁ := L.proper R.fc
          have z₂ := L.proper R.fw
          rw [hw] at z₂
          rcases P 8 with H|H|H|H
          · exact Or.inl H
          · exact False.elim (z₂ H)
          · exact False.elim (z₁ H)
          · exact Or.inr H
        rcases z with hf | hf
        · exact lt_asymm (push L R.da (L.symm R.fw) (hd.trans hw.symm) hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o1)
            (push L (L.symm R.fw) R.ba hw hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o0)
        · exact lt_asymm (push L R.du (L.symm R.fw) (hd.trans hw.symm) (hu.trans hf.symm) (J.ne (by decide : (0 : Fin 12) ≠ 8)) o1)
            (push L (L.symm R.fw) (L.symm R.ub) hw (hf.trans hu.symm) (J.ne (by decide : (8 : Fin 12) ≠ 0)) o0)
      · have z : L.t (q 11) = L.t (q 2) ∨ L.t (q 11) = L.t (q 3) := by
          have z₁ := L.proper R.gu
          have z₂ := L.proper R.gd
          rw [hu] at z₁
          rw [hd] at z₂
          rcases P 11 with H|H|H|H
          · exact Or.inl H
          · exact False.elim (z₂ H)
          · exact Or.inr H
          · exact False.elim (z₁ H)
        rcases z with hg | hg
        · exact lt_asymm (push L (L.symm R.ba) R.gd hg.symm hd.symm (J.ne (by decide : (1 : Fin 12) ≠ 10)) (push L R.wa (L.symm R.gd) (hw.trans hd.symm) hg.symm (J.ne (by decide : (2 : Fin 12) ≠ 11)) o1))
            (push L (L.symm R.da) R.vb hv.symm hd (J.ne (by decide : (10 : Fin 12) ≠ 1)) (push L R.wa (L.symm R.vb) hw hv.symm (J.ne (by decide : (2 : Fin 12) ≠ 4)) o0))
        · exact lt_asymm (push L R.cb R.gd hg.symm hd.symm (J.ne (by decide : (1 : Fin 12) ≠ 10)) (push L R.wc (L.symm R.gd) (hw.trans hd.symm) hg.symm (J.ne (by decide : (3 : Fin 12) ≠ 11)) o1))
            (push L (L.symm R.da) R.vb hv.symm hd (J.ne (by decide : (10 : Fin 12) ≠ 1)) (push L R.wa (L.symm R.vb) hw hv.symm (J.ne (by decide : (2 : Fin 12) ≠ 4)) o0))
    · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = D := by
        have z₁ := L.proper R.fc
        have z₂ := L.proper R.fw
        rw [hw] at z₂
        rcases P 8 with H|H|H|H
        · exact Or.inl H
        · exact False.elim (z₂ H)
        · exact False.elim (z₁ H)
        · exact Or.inr H
      rcases z with hf | hf
      · exact lt_asymm (push L R.fc (L.symm R.da) hf hd.symm (J.ne (by decide : (3 : Fin 12) ≠ 10)) (push L (L.symm R.fw) R.ba hw hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o0))
          (push L (L.symm R.da) R.vc hv.symm hd (J.ne (by decide : (10 : Fin 12) ≠ 3)) (push L R.wa (L.symm R.vb) hw hv.symm (J.ne (by decide : (2 : Fin 12) ≠ 4)) o0))
      · exact lt_asymm (push L R.fc (L.symm R.du) (hf.trans hu.symm) hd.symm (J.ne (by decide : (3 : Fin 12) ≠ 10)) (push L (L.symm R.fw) (L.symm R.ub) hw (hf.trans hu.symm) (J.ne (by decide : (8 : Fin 12) ≠ 0)) o0))
          (push L (L.symm R.da) R.vc hv.symm hd (J.ne (by decide : (10 : Fin 12) ≠ 3)) (push L R.wa (L.symm R.vb) hw hv.symm (J.ne (by decide : (2 : Fin 12) ≠ 4)) o0))
  · have z : L.t (q 10) = L.t (q 1) ∨ L.t (q 10) = L.t (q 3) := by
      have z₁ := L.proper R.da
      have z₂ := L.proper R.du
      rw [hu] at z₂
      rcases P 10 with H|H|H|H
      · exact False.elim (z₁ H)
      · exact Or.inl H
      · exact Or.inr H
      · exact False.elim (z₂ H)
    rcases z with hd | hd
    · rcases cmp L (hd.trans hw.symm) (J.ne (by decide : (10 : Fin 12) ≠ 7)) with o1 | o1
      · have z : L.t (q 11) = L.t (q 2) ∨ L.t (q 11) = L.t (q 3) := by
          have z₁ := L.proper R.gu
          have z₂ := L.proper R.gd
          rw [hu] at z₁
          rw [hd] at z₂
          rcases P 11 with H|H|H|H
          · exact Or.inl H
          · exact False.elim (z₂ H)
          · exact Or.inr H
          · exact False.elim (z₁ H)
        rcases z with hg | hg
        · exact lt_asymm (push L R.gd (L.symm R.ba) hg hd (J.ne (by decide : (10 : Fin 12) ≠ 1)) (push L (L.symm R.gd) R.wa (hd.trans hw.symm) hg (J.ne (by decide : (11 : Fin 12) ≠ 2)) o1))
            (push L R.vb (L.symm R.da) hv hd.symm (J.ne (by decide : (1 : Fin 12) ≠ 10)) (push L (L.symm R.vb) R.wa hw.symm hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) o0))
        · exact lt_asymm (push L R.gd R.cb hg hd (J.ne (by decide : (10 : Fin 12) ≠ 1)) (push L (L.symm R.gd) R.wc (hd.trans hw.symm) hg (J.ne (by decide : (11 : Fin 12) ≠ 3)) o1))
            (push L R.vb (L.symm R.da) hv hd.symm (J.ne (by decide : (1 : Fin 12) ≠ 10)) (push L (L.symm R.vb) R.wa hw.symm hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) o0))
      · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = D := by
          have z₁ := L.proper R.fc
          have z₂ := L.proper R.fw
          rw [hw] at z₂
          rcases P 8 with H|H|H|H
          · exact Or.inl H
          · exact False.elim (z₂ H)
          · exact False.elim (z₁ H)
          · exact Or.inr H
        rcases z with hf | hf
        · exact lt_asymm (push L (L.symm R.fw) R.da (hw.trans hd.symm) hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o1)
            (push L R.ba (L.symm R.fw) hw.symm hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o0)
        · exact lt_asymm (push L (L.symm R.fw) R.du (hw.trans hd.symm) (hf.trans hu.symm) (J.ne (by decide : (8 : Fin 12) ≠ 0)) o1)
            (push L (L.symm R.ub) (L.symm R.fw) hw.symm (hu.trans hf.symm) (J.ne (by decide : (0 : Fin 12) ≠ 8)) o0)
    · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = D := by
        have z₁ := L.proper R.fc
        have z₂ := L.proper R.fw
        rw [hw] at z₂
        rcases P 8 with H|H|H|H
        · exact Or.inl H
        · exact False.elim (z₂ H)
        · exact False.elim (z₁ H)
        · exact Or.inr H
      rcases z with hf | hf
      · exact lt_asymm (push L R.vc (L.symm R.da) hv hd.symm (J.ne (by decide : (3 : Fin 12) ≠ 10)) (push L (L.symm R.vb) R.wa hw.symm hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) o0))
          (push L (L.symm R.da) R.fc hf.symm hd (J.ne (by decide : (10 : Fin 12) ≠ 3)) (push L R.ba (L.symm R.fw) hw.symm hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o0))
      · exact lt_asymm (push L R.vc (L.symm R.da) hv hd.symm (J.ne (by decide : (3 : Fin 12) ≠ 10)) (push L (L.symm R.vb) R.wa hw.symm hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) o0))
          (push L (L.symm R.du) R.fc (hu.trans hf.symm) hd (J.ne (by decide : (10 : Fin 12) ≠ 3)) (push L (L.symm R.ub) (L.symm R.fw) hw.symm (hu.trans hf.symm) (J.ne (by decide : (0 : Fin 12) ≠ 8)) o0))

set_option maxHeartbeats 1700000 in
lemma partDaD {q : Fin 12 → ℕ} (R : Rose L q) (J : Function.Injective q)
    (D : Fin 8) (P : ∀ i, L.t (q i) = L.t (q 2) ∨ L.t (q i) = L.t (q 1) ∨ L.t (q i) = L.t (q 3) ∨ L.t (q i) = D)
    (hu : L.t (q 0) = D) (hv : L.t (q 4) = L.t (q 2)) (hw : L.t (q 7) = D) : False := by
  rcases cmp L hv (J.ne (by decide : (4 : Fin 12) ≠ 2)) with o0 | o0
  · rcases cmp L (hw.trans hu.symm) (J.ne (by decide : (7 : Fin 12) ≠ 0)) with o1 | o1
    · have z : L.t (q 10) = L.t (q 1) ∨ L.t (q 10) = L.t (q 3) := by
        have z₁ := L.proper R.da
        have z₂ := L.proper R.du
        rw [hu] at z₂
        rcases P 10 with H|H|H|H
        · exact False.elim (z₁ H)
        · exact Or.inl H
        · exact Or.inr H
        · exact False.elim (z₂ H)
      rcases z with hd | hd
      · have z : L.t (q 5) = L.t (q 3) ∨ L.t (q 5) = D := by
          have z₁ := L.proper R.eb
          have z₂ := L.proper R.ev
          rw [hv] at z₂
          rcases P 5 with H|H|H|H
          · exact False.elim (z₂ H)
          · exact False.elim (z₁ H)
          · exact Or.inl H
          · exact Or.inr H
        rcases z with he | he
        · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
            have z₁ := L.proper R.fc
            have z₂ := L.proper R.fw
            rw [hw] at z₂
            rcases P 8 with H|H|H|H
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₁ H)
            · exact False.elim (z₂ H)
          rcases z with hf | hf
          · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
              have z₁ := L.proper R.iw
              have z₂ := L.proper R.edgeIf
              rw [hw] at z₁
              rw [hf] at z₂
              rcases P 9 with H|H|H|H
              · exact False.elim (z₂ H)
              · exact Or.inl H
              · exact Or.inr H
              · exact False.elim (z₁ H)
            rcases z with hi | hi
            · exact lt_asymm (push L R.edgeIf (L.symm R.vb) hi (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.iw) R.ub (hw.trans hu.symm) hi (J.ne (by decide : (9 : Fin 12) ≠ 1)) o1))
                (push L R.ev (L.symm R.fc) he (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L (L.symm R.ev) (L.symm R.ca) hv he (J.ne (by decide : (5 : Fin 12) ≠ 3)) o0))
            · exact lt_asymm (push L R.vc (L.symm R.edgeIf) (hv.trans hf.symm) hi.symm (J.ne (by decide : (3 : Fin 12) ≠ 9)) (push L R.ev (L.symm R.fc) he (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L (L.symm R.ev) (L.symm R.ca) hv he (J.ne (by decide : (5 : Fin 12) ≠ 3)) o0)))
                (push L (L.symm R.edgeIf) (L.symm R.ca) hf hi (J.ne (by decide : (9 : Fin 12) ≠ 3)) (push L (L.symm R.fw) R.ua (hw.trans hu.symm) hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o1))
          · exact lt_asymm (push L R.eb (L.symm R.fc) he hf.symm (J.ne (by decide : (1 : Fin 12) ≠ 8)) (push L (L.symm R.ev) (L.symm R.ca) hv he (J.ne (by decide : (5 : Fin 12) ≠ 3)) o0))
              (push L (L.symm R.fw) R.ub (hw.trans hu.symm) hf (J.ne (by decide : (8 : Fin 12) ≠ 1)) o1)
        · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
            have z₁ := L.proper R.fc
            have z₂ := L.proper R.fw
            rw [hw] at z₂
            rcases P 8 with H|H|H|H
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₁ H)
            · exact False.elim (z₂ H)
          rcases z with hf | hf
          · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
              have z₁ := L.proper R.iw
              have z₂ := L.proper R.edgeIf
              rw [hw] at z₁
              rw [hf] at z₂
              rcases P 9 with H|H|H|H
              · exact False.elim (z₂ H)
              · exact Or.inl H
              · exact Or.inr H
              · exact False.elim (z₁ H)
            rcases z with hi | hi
            · exact lt_asymm (push L R.eb (L.symm R.iw) (he.trans hw.symm) hi.symm (J.ne (by decide : (1 : Fin 12) ≠ 9)) (push L (L.symm R.ev) (L.symm R.wa) hv (he.trans hw.symm) (J.ne (by decide : (5 : Fin 12) ≠ 7)) o0))
                (push L (L.symm R.iw) R.ub (hw.trans hu.symm) hi (J.ne (by decide : (9 : Fin 12) ≠ 1)) o1)
            · exact lt_asymm (push L R.vc (L.symm R.edgeIf) (hv.trans hf.symm) hi.symm (J.ne (by decide : (3 : Fin 12) ≠ 9)) (push L R.ev (L.symm R.fw) (he.trans hw.symm) (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L (L.symm R.ev) (L.symm R.wa) hv (he.trans hw.symm) (J.ne (by decide : (5 : Fin 12) ≠ 7)) o0)))
                (push L (L.symm R.edgeIf) (L.symm R.ca) hf hi (J.ne (by decide : (9 : Fin 12) ≠ 3)) (push L (L.symm R.fw) R.ua (hw.trans hu.symm) hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o1))
          · exact lt_asymm (push L R.eb (L.symm R.fw) (he.trans hw.symm) hf.symm (J.ne (by decide : (1 : Fin 12) ≠ 8)) (push L (L.symm R.ev) (L.symm R.wa) hv (he.trans hw.symm) (J.ne (by decide : (5 : Fin 12) ≠ 7)) o0))
              (push L (L.symm R.fw) R.ub (hw.trans hu.symm) hf (J.ne (by decide : (8 : Fin 12) ≠ 1)) o1)
      · have z : L.t (q 5) = L.t (q 3) ∨ L.t (q 5) = D := by
          have z₁ := L.proper R.eb
          have z₂ := L.proper R.ev
          rw [hv] at z₂
          rcases P 5 with H|H|H|H
          · exact False.elim (z₂ H)
          · exact False.elim (z₁ H)
          · exact Or.inl H
          · exact Or.inr H
        rcases z with he | he
        · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
            have z₁ := L.proper R.fc
            have z₂ := L.proper R.fw
            rw [hw] at z₂
            rcases P 8 with H|H|H|H
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₁ H)
            · exact False.elim (z₂ H)
          rcases z with hf | hf
          · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
              have z₁ := L.proper R.iw
              have z₂ := L.proper R.edgeIf
              rw [hw] at z₁
              rw [hf] at z₂
              rcases P 9 with H|H|H|H
              · exact False.elim (z₂ H)
              · exact Or.inl H
              · exact Or.inr H
              · exact False.elim (z₁ H)
            rcases z with hi | hi
            · exact lt_asymm (push L R.edgeIf (L.symm R.vb) hi (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.iw) R.ub (hw.trans hu.symm) hi (J.ne (by decide : (9 : Fin 12) ≠ 1)) o1))
                (push L R.ev (L.symm R.fc) he (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L (L.symm R.ev) (L.symm R.ca) hv he (J.ne (by decide : (5 : Fin 12) ≠ 3)) o0))
            · exact lt_asymm (push L R.vc (L.symm R.edgeIf) (hv.trans hf.symm) hi.symm (J.ne (by decide : (3 : Fin 12) ≠ 9)) (push L R.ev (L.symm R.fc) he (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L (L.symm R.ev) (L.symm R.ca) hv he (J.ne (by decide : (5 : Fin 12) ≠ 3)) o0)))
                (push L (L.symm R.edgeIf) (L.symm R.ca) hf hi (J.ne (by decide : (9 : Fin 12) ≠ 3)) (push L (L.symm R.fw) R.ua (hw.trans hu.symm) hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o1))
          · exact lt_asymm (push L R.eb (L.symm R.fc) he hf.symm (J.ne (by decide : (1 : Fin 12) ≠ 8)) (push L (L.symm R.ev) (L.symm R.ca) hv he (J.ne (by decide : (5 : Fin 12) ≠ 3)) o0))
              (push L (L.symm R.fw) R.ub (hw.trans hu.symm) hf (J.ne (by decide : (8 : Fin 12) ≠ 1)) o1)
        · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
            have z₁ := L.proper R.fc
            have z₂ := L.proper R.fw
            rw [hw] at z₂
            rcases P 8 with H|H|H|H
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₁ H)
            · exact False.elim (z₂ H)
          rcases z with hf | hf
          · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
              have z₁ := L.proper R.iw
              have z₂ := L.proper R.edgeIf
              rw [hw] at z₁
              rw [hf] at z₂
              rcases P 9 with H|H|H|H
              · exact False.elim (z₂ H)
              · exact Or.inl H
              · exact Or.inr H
              · exact False.elim (z₁ H)
            rcases z with hi | hi
            · exact lt_asymm (push L R.eb (L.symm R.iw) (he.trans hw.symm) hi.symm (J.ne (by decide : (1 : Fin 12) ≠ 9)) (push L (L.symm R.ev) (L.symm R.wa) hv (he.trans hw.symm) (J.ne (by decide : (5 : Fin 12) ≠ 7)) o0))
                (push L (L.symm R.iw) R.ub (hw.trans hu.symm) hi (J.ne (by decide : (9 : Fin 12) ≠ 1)) o1)
            · exact lt_asymm (push L R.vc (L.symm R.edgeIf) (hv.trans hf.symm) hi.symm (J.ne (by decide : (3 : Fin 12) ≠ 9)) (push L R.ev (L.symm R.fw) (he.trans hw.symm) (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L (L.symm R.ev) (L.symm R.wa) hv (he.trans hw.symm) (J.ne (by decide : (5 : Fin 12) ≠ 7)) o0)))
                (push L (L.symm R.edgeIf) (L.symm R.ca) hf hi (J.ne (by decide : (9 : Fin 12) ≠ 3)) (push L (L.symm R.fw) R.ua (hw.trans hu.symm) hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o1))
          · exact lt_asymm (push L R.eb (L.symm R.fw) (he.trans hw.symm) hf.symm (J.ne (by decide : (1 : Fin 12) ≠ 8)) (push L (L.symm R.ev) (L.symm R.wa) hv (he.trans hw.symm) (J.ne (by decide : (5 : Fin 12) ≠ 7)) o0))
              (push L (L.symm R.fw) R.ub (hw.trans hu.symm) hf (J.ne (by decide : (8 : Fin 12) ≠ 1)) o1)
    · have z : L.t (q 10) = L.t (q 1) ∨ L.t (q 10) = L.t (q 3) := by
        have z₁ := L.proper R.da
        have z₂ := L.proper R.du
        rw [hu] at z₂
        rcases P 10 with H|H|H|H
        · exact False.elim (z₁ H)
        · exact Or.inl H
        · exact Or.inr H
        · exact False.elim (z₂ H)
      rcases z with hd | hd
      · have z : L.t (q 11) = L.t (q 2) ∨ L.t (q 11) = L.t (q 3) := by
          have z₁ := L.proper R.gu
          have z₂ := L.proper R.gd
          rw [hu] at z₁
          rw [hd] at z₂
          rcases P 11 with H|H|H|H
          · exact Or.inl H
          · exact False.elim (z₂ H)
          · exact Or.inr H
          · exact False.elim (z₁ H)
        rcases z with hg | hg
        · exact lt_asymm (push L R.ba (L.symm R.gd) hd.symm hg.symm (J.ne (by decide : (2 : Fin 12) ≠ 11)) (push L R.vb (L.symm R.da) hv hd.symm (J.ne (by decide : (1 : Fin 12) ≠ 10)) o0))
            (push L (L.symm R.gu) R.wa (hu.trans hw.symm) hg (J.ne (by decide : (11 : Fin 12) ≠ 2)) o1)
        · exact lt_asymm (push L (L.symm R.cb) (L.symm R.gd) hd.symm hg.symm (J.ne (by decide : (3 : Fin 12) ≠ 11)) (push L R.vb (L.symm R.da) hv hd.symm (J.ne (by decide : (1 : Fin 12) ≠ 10)) o0))
            (push L (L.symm R.gu) R.wc (hu.trans hw.symm) hg (J.ne (by decide : (11 : Fin 12) ≠ 3)) o1)
      · exact lt_asymm (push L (L.symm R.du) R.wc (hu.trans hw.symm) hd (J.ne (by decide : (10 : Fin 12) ≠ 3)) o1)
          (push L R.vc (L.symm R.da) hv hd.symm (J.ne (by decide : (3 : Fin 12) ≠ 10)) o0)
  · rcases cmp L (hw.trans hu.symm) (J.ne (by decide : (7 : Fin 12) ≠ 0)) with o1 | o1
    · have z : L.t (q 10) = L.t (q 1) ∨ L.t (q 10) = L.t (q 3) := by
        have z₁ := L.proper R.da
        have z₂ := L.proper R.du
        rw [hu] at z₂
        rcases P 10 with H|H|H|H
        · exact False.elim (z₁ H)
        · exact Or.inl H
        · exact Or.inr H
        · exact False.elim (z₂ H)
      rcases z with hd | hd
      · have z : L.t (q 11) = L.t (q 2) ∨ L.t (q 11) = L.t (q 3) := by
          have z₁ := L.proper R.gu
          have z₂ := L.proper R.gd
          rw [hu] at z₁
          rw [hd] at z₂
          rcases P 11 with H|H|H|H
          · exact Or.inl H
          · exact False.elim (z₂ H)
          · exact Or.inr H
          · exact False.elim (z₁ H)
        rcases z with hg | hg
        · exact lt_asymm (push L (L.symm R.gd) R.ba hd hg (J.ne (by decide : (11 : Fin 12) ≠ 2)) (push L (L.symm R.da) R.vb hv.symm hd (J.ne (by decide : (10 : Fin 12) ≠ 1)) o0))
            (push L R.wa (L.symm R.gu) (hw.trans hu.symm) hg.symm (J.ne (by decide : (2 : Fin 12) ≠ 11)) o1)
        · exact lt_asymm (push L (L.symm R.gd) (L.symm R.cb) hd hg (J.ne (by decide : (11 : Fin 12) ≠ 3)) (push L (L.symm R.da) R.vb hv.symm hd (J.ne (by decide : (10 : Fin 12) ≠ 1)) o0))
            (push L R.wc (L.symm R.gu) (hw.trans hu.symm) hg.symm (J.ne (by decide : (3 : Fin 12) ≠ 11)) o1)
      · exact lt_asymm (push L R.wc (L.symm R.du) (hw.trans hu.symm) hd.symm (J.ne (by decide : (3 : Fin 12) ≠ 10)) o1)
          (push L (L.symm R.da) R.vc hv.symm hd (J.ne (by decide : (10 : Fin 12) ≠ 3)) o0)
    · have z : L.t (q 10) = L.t (q 1) ∨ L.t (q 10) = L.t (q 3) := by
        have z₁ := L.proper R.da
        have z₂ := L.proper R.du
        rw [hu] at z₂
        rcases P 10 with H|H|H|H
        · exact False.elim (z₁ H)
        · exact Or.inl H
        · exact Or.inr H
        · exact False.elim (z₂ H)
      rcases z with hd | hd
      · have z : L.t (q 5) = L.t (q 3) ∨ L.t (q 5) = D := by
          have z₁ := L.proper R.eb
          have z₂ := L.proper R.ev
          rw [hv] at z₂
          rcases P 5 with H|H|H|H
          · exact False.elim (z₂ H)
          · exact False.elim (z₁ H)
          · exact Or.inl H
          · exact Or.inr H
        rcases z with he | he
        · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
            have z₁ := L.proper R.fc
            have z₂ := L.proper R.fw
            rw [hw] at z₂
            rcases P 8 with H|H|H|H
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₁ H)
            · exact False.elim (z₂ H)
          rcases z with hf | hf
          · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
              have z₁ := L.proper R.iw
              have z₂ := L.proper R.edgeIf
              rw [hw] at z₁
              rw [hf] at z₂
              rcases P 9 with H|H|H|H
              · exact False.elim (z₂ H)
              · exact Or.inl H
              · exact Or.inr H
              · exact False.elim (z₁ H)
            rcases z with hi | hi
            · exact lt_asymm (push L (L.symm R.vb) R.edgeIf hi.symm (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L R.ub (L.symm R.iw) (hu.trans hw.symm) hi.symm (J.ne (by decide : (1 : Fin 12) ≠ 9)) o1))
                (push L (L.symm R.fc) R.ev he.symm (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.ca) (L.symm R.ev) hv.symm he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) o0))
            · exact lt_asymm (push L (L.symm R.edgeIf) R.vc (hf.trans hv.symm) hi (J.ne (by decide : (9 : Fin 12) ≠ 3)) (push L (L.symm R.fc) R.ev he.symm (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.ca) (L.symm R.ev) hv.symm he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) o0)))
                (push L (L.symm R.ca) (L.symm R.edgeIf) hf.symm hi.symm (J.ne (by decide : (3 : Fin 12) ≠ 9)) (push L R.ua (L.symm R.fw) (hu.trans hw.symm) hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o1))
          · exact lt_asymm (push L (L.symm R.fc) R.eb he.symm hf (J.ne (by decide : (8 : Fin 12) ≠ 1)) (push L (L.symm R.ca) (L.symm R.ev) hv.symm he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) o0))
              (push L R.ub (L.symm R.fw) (hu.trans hw.symm) hf.symm (J.ne (by decide : (1 : Fin 12) ≠ 8)) o1)
        · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
            have z₁ := L.proper R.fc
            have z₂ := L.proper R.fw
            rw [hw] at z₂
            rcases P 8 with H|H|H|H
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₁ H)
            · exact False.elim (z₂ H)
          rcases z with hf | hf
          · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
              have z₁ := L.proper R.iw
              have z₂ := L.proper R.edgeIf
              rw [hw] at z₁
              rw [hf] at z₂
              rcases P 9 with H|H|H|H
              · exact False.elim (z₂ H)
              · exact Or.inl H
              · exact Or.inr H
              · exact False.elim (z₁ H)
            rcases z with hi | hi
            · exact lt_asymm (push L (L.symm R.iw) R.eb (hw.trans he.symm) hi (J.ne (by decide : (9 : Fin 12) ≠ 1)) (push L (L.symm R.wa) (L.symm R.ev) hv.symm (hw.trans he.symm) (J.ne (by decide : (7 : Fin 12) ≠ 5)) o0))
                (push L R.ub (L.symm R.iw) (hu.trans hw.symm) hi.symm (J.ne (by decide : (1 : Fin 12) ≠ 9)) o1)
            · exact lt_asymm (push L (L.symm R.edgeIf) R.vc (hf.trans hv.symm) hi (J.ne (by decide : (9 : Fin 12) ≠ 3)) (push L (L.symm R.fw) R.ev (hw.trans he.symm) (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.wa) (L.symm R.ev) hv.symm (hw.trans he.symm) (J.ne (by decide : (7 : Fin 12) ≠ 5)) o0)))
                (push L (L.symm R.ca) (L.symm R.edgeIf) hf.symm hi.symm (J.ne (by decide : (3 : Fin 12) ≠ 9)) (push L R.ua (L.symm R.fw) (hu.trans hw.symm) hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o1))
          · exact lt_asymm (push L (L.symm R.fw) R.eb (hw.trans he.symm) hf (J.ne (by decide : (8 : Fin 12) ≠ 1)) (push L (L.symm R.wa) (L.symm R.ev) hv.symm (hw.trans he.symm) (J.ne (by decide : (7 : Fin 12) ≠ 5)) o0))
              (push L R.ub (L.symm R.fw) (hu.trans hw.symm) hf.symm (J.ne (by decide : (1 : Fin 12) ≠ 8)) o1)
      · have z : L.t (q 5) = L.t (q 3) ∨ L.t (q 5) = D := by
          have z₁ := L.proper R.eb
          have z₂ := L.proper R.ev
          rw [hv] at z₂
          rcases P 5 with H|H|H|H
          · exact False.elim (z₂ H)
          · exact False.elim (z₁ H)
          · exact Or.inl H
          · exact Or.inr H
        rcases z with he | he
        · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
            have z₁ := L.proper R.fc
            have z₂ := L.proper R.fw
            rw [hw] at z₂
            rcases P 8 with H|H|H|H
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₁ H)
            · exact False.elim (z₂ H)
          rcases z with hf | hf
          · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
              have z₁ := L.proper R.iw
              have z₂ := L.proper R.edgeIf
              rw [hw] at z₁
              rw [hf] at z₂
              rcases P 9 with H|H|H|H
              · exact False.elim (z₂ H)
              · exact Or.inl H
              · exact Or.inr H
              · exact False.elim (z₁ H)
            rcases z with hi | hi
            · exact lt_asymm (push L (L.symm R.vb) R.edgeIf hi.symm (hv.trans hf.symm) (J.ne (by decide : (4 : Fin 12) ≠ 8)) (push L R.ub (L.symm R.iw) (hu.trans hw.symm) hi.symm (J.ne (by decide : (1 : Fin 12) ≠ 9)) o1))
                (push L (L.symm R.fc) R.ev he.symm (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.ca) (L.symm R.ev) hv.symm he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) o0))
            · exact lt_asymm (push L (L.symm R.edgeIf) R.vc (hf.trans hv.symm) hi (J.ne (by decide : (9 : Fin 12) ≠ 3)) (push L (L.symm R.fc) R.ev he.symm (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.ca) (L.symm R.ev) hv.symm he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) o0)))
                (push L (L.symm R.ca) (L.symm R.edgeIf) hf.symm hi.symm (J.ne (by decide : (3 : Fin 12) ≠ 9)) (push L R.ua (L.symm R.fw) (hu.trans hw.symm) hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o1))
          · exact lt_asymm (push L (L.symm R.fc) R.eb he.symm hf (J.ne (by decide : (8 : Fin 12) ≠ 1)) (push L (L.symm R.ca) (L.symm R.ev) hv.symm he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) o0))
              (push L R.ub (L.symm R.fw) (hu.trans hw.symm) hf.symm (J.ne (by decide : (1 : Fin 12) ≠ 8)) o1)
        · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
            have z₁ := L.proper R.fc
            have z₂ := L.proper R.fw
            rw [hw] at z₂
            rcases P 8 with H|H|H|H
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₁ H)
            · exact False.elim (z₂ H)
          rcases z with hf | hf
          · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
              have z₁ := L.proper R.iw
              have z₂ := L.proper R.edgeIf
              rw [hw] at z₁
              rw [hf] at z₂
              rcases P 9 with H|H|H|H
              · exact False.elim (z₂ H)
              · exact Or.inl H
              · exact Or.inr H
              · exact False.elim (z₁ H)
            rcases z with hi | hi
            · exact lt_asymm (push L (L.symm R.iw) R.eb (hw.trans he.symm) hi (J.ne (by decide : (9 : Fin 12) ≠ 1)) (push L (L.symm R.wa) (L.symm R.ev) hv.symm (hw.trans he.symm) (J.ne (by decide : (7 : Fin 12) ≠ 5)) o0))
                (push L R.ub (L.symm R.iw) (hu.trans hw.symm) hi.symm (J.ne (by decide : (1 : Fin 12) ≠ 9)) o1)
            · exact lt_asymm (push L (L.symm R.edgeIf) R.vc (hf.trans hv.symm) hi (J.ne (by decide : (9 : Fin 12) ≠ 3)) (push L (L.symm R.fw) R.ev (hw.trans he.symm) (hf.trans hv.symm) (J.ne (by decide : (8 : Fin 12) ≠ 4)) (push L (L.symm R.wa) (L.symm R.ev) hv.symm (hw.trans he.symm) (J.ne (by decide : (7 : Fin 12) ≠ 5)) o0)))
                (push L (L.symm R.ca) (L.symm R.edgeIf) hf.symm hi.symm (J.ne (by decide : (3 : Fin 12) ≠ 9)) (push L R.ua (L.symm R.fw) (hu.trans hw.symm) hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o1))
          · exact lt_asymm (push L (L.symm R.fw) R.eb (hw.trans he.symm) hf (J.ne (by decide : (8 : Fin 12) ≠ 1)) (push L (L.symm R.wa) (L.symm R.ev) hv.symm (hw.trans he.symm) (J.ne (by decide : (7 : Fin 12) ≠ 5)) o0))
              (push L R.ub (L.symm R.fw) (hu.trans hw.symm) hf.symm (J.ne (by decide : (1 : Fin 12) ≠ 8)) o1)

set_option maxHeartbeats 1700000 in
lemma partDDb {q : Fin 12 → ℕ} (R : Rose L q) (J : Function.Injective q)
    (D : Fin 8) (P : ∀ i, L.t (q i) = L.t (q 2) ∨ L.t (q i) = L.t (q 1) ∨ L.t (q i) = L.t (q 3) ∨ L.t (q i) = D)
    (hu : L.t (q 0) = D) (hv : L.t (q 4) = D) (hw : L.t (q 7) = L.t (q 1)) : False := by
  rcases cmp L hw (J.ne (by decide : (7 : Fin 12) ≠ 1)) with o0 | o0
  · rcases cmp L (hu.trans hv.symm) (J.ne (by decide : (0 : Fin 12) ≠ 4)) with o1 | o1
    · have z : L.t (q 10) = L.t (q 1) ∨ L.t (q 10) = L.t (q 3) := by
        have z₁ := L.proper R.da
        have z₂ := L.proper R.du
        rw [hu] at z₂
        rcases P 10 with H|H|H|H
        · exact False.elim (z₁ H)
        · exact Or.inl H
        · exact Or.inr H
        · exact False.elim (z₂ H)
      rcases z with hd | hd
      · rcases cmp L (hd.trans hw.symm) (J.ne (by decide : (10 : Fin 12) ≠ 7)) with o2 | o2
        · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = D := by
            have z₁ := L.proper R.fc
            have z₂ := L.proper R.fw
            rw [hw] at z₂
            rcases P 8 with H|H|H|H
            · exact Or.inl H
            · exact False.elim (z₂ H)
            · exact False.elim (z₁ H)
            · exact Or.inr H
          rcases z with hf | hf
          · exact lt_asymm (push L R.da (L.symm R.fw) (hd.trans hw.symm) hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o2)
              (push L (L.symm R.fw) R.ba hw hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o0)
          · exact lt_asymm (push L R.du (L.symm R.fw) (hd.trans hw.symm) (hu.trans hf.symm) (J.ne (by decide : (0 : Fin 12) ≠ 8)) o2)
              (push L (L.symm R.fw) (L.symm R.ub) hw (hf.trans hu.symm) (J.ne (by decide : (8 : Fin 12) ≠ 0)) o0)
        · have z : L.t (q 11) = L.t (q 2) ∨ L.t (q 11) = L.t (q 3) := by
            have z₁ := L.proper R.gu
            have z₂ := L.proper R.gd
            rw [hu] at z₁
            rw [hd] at z₂
            rcases P 11 with H|H|H|H
            · exact Or.inl H
            · exact False.elim (z₂ H)
            · exact Or.inr H
            · exact False.elim (z₁ H)
          rcases z with hg | hg
          · exact lt_asymm (push L (L.symm R.gd) R.ba hd hg (J.ne (by decide : (11 : Fin 12) ≠ 2)) (push L (L.symm R.du) R.vb (hu.trans hv.symm) hd (J.ne (by decide : (10 : Fin 12) ≠ 1)) o1))
              (push L R.wa (L.symm R.gd) (hw.trans hd.symm) hg.symm (J.ne (by decide : (2 : Fin 12) ≠ 11)) o2)
          · exact lt_asymm (push L R.wc (L.symm R.gd) (hw.trans hd.symm) hg.symm (J.ne (by decide : (3 : Fin 12) ≠ 11)) o2)
              (push L (L.symm R.gu) R.vc (hu.trans hv.symm) hg (J.ne (by decide : (11 : Fin 12) ≠ 3)) o1)
      · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = D := by
          have z₁ := L.proper R.fc
          have z₂ := L.proper R.fw
          rw [hw] at z₂
          rcases P 8 with H|H|H|H
          · exact Or.inl H
          · exact False.elim (z₂ H)
          · exact False.elim (z₁ H)
          · exact Or.inr H
        rcases z with hf | hf
        · exact lt_asymm (push L R.fc (L.symm R.da) hf hd.symm (J.ne (by decide : (3 : Fin 12) ≠ 10)) (push L (L.symm R.fw) R.ba hw hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o0))
            (push L (L.symm R.du) R.vc (hu.trans hv.symm) hd (J.ne (by decide : (10 : Fin 12) ≠ 3)) o1)
        · exact lt_asymm (push L R.fc (L.symm R.du) (hf.trans hu.symm) hd.symm (J.ne (by decide : (3 : Fin 12) ≠ 10)) (push L (L.symm R.fw) (L.symm R.ub) hw (hf.trans hu.symm) (J.ne (by decide : (8 : Fin 12) ≠ 0)) o0))
            (push L (L.symm R.du) R.vc (hu.trans hv.symm) hd (J.ne (by decide : (10 : Fin 12) ≠ 3)) o1)
    · have z : L.t (q 5) = L.t (q 2) ∨ L.t (q 5) = L.t (q 3) := by
        have z₁ := L.proper R.eb
        have z₂ := L.proper R.ev
        rw [hv] at z₂
        rcases P 5 with H|H|H|H
        · exact Or.inl H
        · exact False.elim (z₁ H)
        · exact Or.inr H
        · exact False.elim (z₂ H)
      rcases z with he | he
      · exact lt_asymm (push L (L.symm R.ev) R.ua (hv.trans hu.symm) he (J.ne (by decide : (5 : Fin 12) ≠ 2)) o1)
          (push L R.wa (L.symm R.eb) hw he.symm (J.ne (by decide : (2 : Fin 12) ≠ 5)) o0)
      · have z : L.t (q 6) = L.t (q 2) ∨ L.t (q 6) = L.t (q 1) := by
          have z₁ := L.proper R.hv
          have z₂ := L.proper R.he
          rw [hv] at z₁
          rw [he] at z₂
          rcases P 6 with H|H|H|H
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₂ H)
          · exact False.elim (z₁ H)
        rcases z with hh | hh
        · exact lt_asymm (push L R.ca (L.symm R.he) he.symm hh.symm (J.ne (by decide : (2 : Fin 12) ≠ 6)) (push L R.wc (L.symm R.eb) hw he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) o0))
            (push L (L.symm R.hv) R.ua (hv.trans hu.symm) hh (J.ne (by decide : (6 : Fin 12) ≠ 2)) o1)
        · exact lt_asymm (push L R.cb (L.symm R.he) he.symm hh.symm (J.ne (by decide : (1 : Fin 12) ≠ 6)) (push L R.wc (L.symm R.eb) hw he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) o0))
            (push L (L.symm R.hv) R.ub (hv.trans hu.symm) hh (J.ne (by decide : (6 : Fin 12) ≠ 1)) o1)
  · rcases cmp L (hu.trans hv.symm) (J.ne (by decide : (0 : Fin 12) ≠ 4)) with o1 | o1
    · have z : L.t (q 5) = L.t (q 2) ∨ L.t (q 5) = L.t (q 3) := by
        have z₁ := L.proper R.eb
        have z₂ := L.proper R.ev
        rw [hv] at z₂
        rcases P 5 with H|H|H|H
        · exact Or.inl H
        · exact False.elim (z₁ H)
        · exact Or.inr H
        · exact False.elim (z₂ H)
      rcases z with he | he
      · exact lt_asymm (push L R.ua (L.symm R.ev) (hu.trans hv.symm) he.symm (J.ne (by decide : (2 : Fin 12) ≠ 5)) o1)
          (push L (L.symm R.eb) R.wa hw.symm he (J.ne (by decide : (5 : Fin 12) ≠ 2)) o0)
      · have z : L.t (q 6) = L.t (q 2) ∨ L.t (q 6) = L.t (q 1) := by
          have z₁ := L.proper R.hv
          have z₂ := L.proper R.he
          rw [hv] at z₁
          rw [he] at z₂
          rcases P 6 with H|H|H|H
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₂ H)
          · exact False.elim (z₁ H)
        rcases z with hh | hh
        · exact lt_asymm (push L (L.symm R.he) R.ca he hh (J.ne (by decide : (6 : Fin 12) ≠ 2)) (push L (L.symm R.eb) R.wc hw.symm he (J.ne (by decide : (5 : Fin 12) ≠ 3)) o0))
            (push L R.ua (L.symm R.hv) (hu.trans hv.symm) hh.symm (J.ne (by decide : (2 : Fin 12) ≠ 6)) o1)
        · exact lt_asymm (push L (L.symm R.he) R.cb he hh (J.ne (by decide : (6 : Fin 12) ≠ 1)) (push L (L.symm R.eb) R.wc hw.symm he (J.ne (by decide : (5 : Fin 12) ≠ 3)) o0))
            (push L R.ub (L.symm R.hv) (hu.trans hv.symm) hh.symm (J.ne (by decide : (1 : Fin 12) ≠ 6)) o1)
    · have z : L.t (q 10) = L.t (q 1) ∨ L.t (q 10) = L.t (q 3) := by
        have z₁ := L.proper R.da
        have z₂ := L.proper R.du
        rw [hu] at z₂
        rcases P 10 with H|H|H|H
        · exact False.elim (z₁ H)
        · exact Or.inl H
        · exact Or.inr H
        · exact False.elim (z₂ H)
      rcases z with hd | hd
      · rcases cmp L (hd.trans hw.symm) (J.ne (by decide : (10 : Fin 12) ≠ 7)) with o2 | o2
        · have z : L.t (q 11) = L.t (q 2) ∨ L.t (q 11) = L.t (q 3) := by
            have z₁ := L.proper R.gu
            have z₂ := L.proper R.gd
            rw [hu] at z₁
            rw [hd] at z₂
            rcases P 11 with H|H|H|H
            · exact Or.inl H
            · exact False.elim (z₂ H)
            · exact Or.inr H
            · exact False.elim (z₁ H)
          rcases z with hg | hg
          · exact lt_asymm (push L R.ba (L.symm R.gd) hd.symm hg.symm (J.ne (by decide : (2 : Fin 12) ≠ 11)) (push L R.vb (L.symm R.du) (hv.trans hu.symm) hd.symm (J.ne (by decide : (1 : Fin 12) ≠ 10)) o1))
              (push L (L.symm R.gd) R.wa (hd.trans hw.symm) hg (J.ne (by decide : (11 : Fin 12) ≠ 2)) o2)
          · exact lt_asymm (push L (L.symm R.gd) R.wc (hd.trans hw.symm) hg (J.ne (by decide : (11 : Fin 12) ≠ 3)) o2)
              (push L R.vc (L.symm R.gu) (hv.trans hu.symm) hg.symm (J.ne (by decide : (3 : Fin 12) ≠ 11)) o1)
        · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = D := by
            have z₁ := L.proper R.fc
            have z₂ := L.proper R.fw
            rw [hw] at z₂
            rcases P 8 with H|H|H|H
            · exact Or.inl H
            · exact False.elim (z₂ H)
            · exact False.elim (z₁ H)
            · exact Or.inr H
          rcases z with hf | hf
          · exact lt_asymm (push L (L.symm R.fw) R.da (hw.trans hd.symm) hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o2)
              (push L R.ba (L.symm R.fw) hw.symm hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o0)
          · exact lt_asymm (push L (L.symm R.fw) R.du (hw.trans hd.symm) (hf.trans hu.symm) (J.ne (by decide : (8 : Fin 12) ≠ 0)) o2)
              (push L (L.symm R.ub) (L.symm R.fw) hw.symm (hu.trans hf.symm) (J.ne (by decide : (0 : Fin 12) ≠ 8)) o0)
      · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = D := by
          have z₁ := L.proper R.fc
          have z₂ := L.proper R.fw
          rw [hw] at z₂
          rcases P 8 with H|H|H|H
          · exact Or.inl H
          · exact False.elim (z₂ H)
          · exact False.elim (z₁ H)
          · exact Or.inr H
        rcases z with hf | hf
        · exact lt_asymm (push L (L.symm R.da) R.fc hf.symm hd (J.ne (by decide : (10 : Fin 12) ≠ 3)) (push L R.ba (L.symm R.fw) hw.symm hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o0))
            (push L R.vc (L.symm R.du) (hv.trans hu.symm) hd.symm (J.ne (by decide : (3 : Fin 12) ≠ 10)) o1)
        · exact lt_asymm (push L (L.symm R.du) R.fc (hu.trans hf.symm) hd (J.ne (by decide : (10 : Fin 12) ≠ 3)) (push L (L.symm R.ub) (L.symm R.fw) hw.symm (hu.trans hf.symm) (J.ne (by decide : (0 : Fin 12) ≠ 8)) o0))
            (push L R.vc (L.symm R.du) (hv.trans hu.symm) hd.symm (J.ne (by decide : (3 : Fin 12) ≠ 10)) o1)

set_option maxHeartbeats 1700000 in
lemma partDDD {q : Fin 12 → ℕ} (R : Rose L q) (J : Function.Injective q)
    (D : Fin 8) (P : ∀ i, L.t (q i) = L.t (q 2) ∨ L.t (q i) = L.t (q 1) ∨ L.t (q i) = L.t (q 3) ∨ L.t (q i) = D)
    (hu : L.t (q 0) = D) (hv : L.t (q 4) = D) (hw : L.t (q 7) = D) : False := by
  rcases cmp L (hu.trans hv.symm) (J.ne (by decide : (0 : Fin 12) ≠ 4)) with o0 | o0
  · rcases cmp L (hv.trans hw.symm) (J.ne (by decide : (4 : Fin 12) ≠ 7)) with o1 | o1
    · have z : L.t (q 5) = L.t (q 2) ∨ L.t (q 5) = L.t (q 3) := by
        have z₁ := L.proper R.eb
        have z₂ := L.proper R.ev
        rw [hv] at z₂
        rcases P 5 with H|H|H|H
        · exact Or.inl H
        · exact False.elim (z₁ H)
        · exact Or.inr H
        · exact False.elim (z₂ H)
      rcases z with he | he
      · exact lt_asymm (push L (L.symm R.ev) R.wa (hv.trans hw.symm) he (J.ne (by decide : (5 : Fin 12) ≠ 2)) o1)
          (push L R.ua (L.symm R.ev) (hu.trans hv.symm) he.symm (J.ne (by decide : (2 : Fin 12) ≠ 5)) o0)
      · have z : L.t (q 6) = L.t (q 2) ∨ L.t (q 6) = L.t (q 1) := by
          have z₁ := L.proper R.hv
          have z₂ := L.proper R.he
          rw [hv] at z₁
          rw [he] at z₂
          rcases P 6 with H|H|H|H
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₂ H)
          · exact False.elim (z₁ H)
        rcases z with hh | hh
        · exact lt_asymm (push L (L.symm R.hv) R.wa (hv.trans hw.symm) hh (J.ne (by decide : (6 : Fin 12) ≠ 2)) o1)
            (push L R.ua (L.symm R.hv) (hu.trans hv.symm) hh.symm (J.ne (by decide : (2 : Fin 12) ≠ 6)) o0)
        · exact lt_asymm (push L (L.symm R.cb) R.he hh.symm he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) (push L R.ub (L.symm R.hv) (hu.trans hv.symm) hh.symm (J.ne (by decide : (1 : Fin 12) ≠ 6)) o0))
            (push L (L.symm R.ev) R.wc (hv.trans hw.symm) he (J.ne (by decide : (5 : Fin 12) ≠ 3)) o1)
    · rcases cmp L (hw.trans hu.symm) (J.ne (by decide : (7 : Fin 12) ≠ 0)) with o2 | o2
      · have z : L.t (q 10) = L.t (q 1) ∨ L.t (q 10) = L.t (q 3) := by
          have z₁ := L.proper R.da
          have z₂ := L.proper R.du
          rw [hu] at z₂
          rcases P 10 with H|H|H|H
          · exact False.elim (z₁ H)
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₂ H)
        rcases z with hd | hd
        · have z : L.t (q 11) = L.t (q 2) ∨ L.t (q 11) = L.t (q 3) := by
            have z₁ := L.proper R.gu
            have z₂ := L.proper R.gd
            rw [hu] at z₁
            rw [hd] at z₂
            rcases P 11 with H|H|H|H
            · exact Or.inl H
            · exact False.elim (z₂ H)
            · exact Or.inr H
            · exact False.elim (z₁ H)
          rcases z with hg | hg
          · exact lt_asymm (push L (L.symm R.gd) R.ba hd hg (J.ne (by decide : (11 : Fin 12) ≠ 2)) (push L (L.symm R.du) R.vb (hu.trans hv.symm) hd (J.ne (by decide : (10 : Fin 12) ≠ 1)) o0))
              (push L R.wa (L.symm R.gu) (hw.trans hu.symm) hg.symm (J.ne (by decide : (2 : Fin 12) ≠ 11)) o2)
          · exact lt_asymm (push L R.wc (L.symm R.gu) (hw.trans hu.symm) hg.symm (J.ne (by decide : (3 : Fin 12) ≠ 11)) o2)
              (push L (L.symm R.gu) R.vc (hu.trans hv.symm) hg (J.ne (by decide : (11 : Fin 12) ≠ 3)) o0)
        · exact lt_asymm (push L R.wc (L.symm R.du) (hw.trans hu.symm) hd.symm (J.ne (by decide : (3 : Fin 12) ≠ 10)) o2)
            (push L (L.symm R.du) R.vc (hu.trans hv.symm) hd (J.ne (by decide : (10 : Fin 12) ≠ 3)) o0)
      · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
          have z₁ := L.proper R.fc
          have z₂ := L.proper R.fw
          rw [hw] at z₂
          rcases P 8 with H|H|H|H
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₁ H)
          · exact False.elim (z₂ H)
        rcases z with hf | hf
        · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
            have z₁ := L.proper R.iw
            have z₂ := L.proper R.edgeIf
            rw [hw] at z₁
            rw [hf] at z₂
            rcases P 9 with H|H|H|H
            · exact False.elim (z₂ H)
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₁ H)
          rcases z with hi | hi
          · exact lt_asymm (push L R.ub (L.symm R.iw) (hu.trans hw.symm) hi.symm (J.ne (by decide : (1 : Fin 12) ≠ 9)) o2)
              (push L (L.symm R.iw) R.vb (hw.trans hv.symm) hi (J.ne (by decide : (9 : Fin 12) ≠ 1)) o1)
          · exact lt_asymm (push L R.edgeIf R.ca hi hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) (push L (L.symm R.iw) R.vc (hw.trans hv.symm) hi (J.ne (by decide : (9 : Fin 12) ≠ 3)) o1))
              (push L R.ua (L.symm R.fw) (hu.trans hw.symm) hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) o2)
        · exact lt_asymm (push L R.ub (L.symm R.fw) (hu.trans hw.symm) hf.symm (J.ne (by decide : (1 : Fin 12) ≠ 8)) o2)
            (push L (L.symm R.fw) R.vb (hw.trans hv.symm) hf (J.ne (by decide : (8 : Fin 12) ≠ 1)) o1)
  · rcases cmp L (hv.trans hw.symm) (J.ne (by decide : (4 : Fin 12) ≠ 7)) with o1 | o1
    · rcases cmp L (hw.trans hu.symm) (J.ne (by decide : (7 : Fin 12) ≠ 0)) with o2 | o2
      · have z : L.t (q 8) = L.t (q 2) ∨ L.t (q 8) = L.t (q 1) := by
          have z₁ := L.proper R.fc
          have z₂ := L.proper R.fw
          rw [hw] at z₂
          rcases P 8 with H|H|H|H
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₁ H)
          · exact False.elim (z₂ H)
        rcases z with hf | hf
        · have z : L.t (q 9) = L.t (q 1) ∨ L.t (q 9) = L.t (q 3) := by
            have z₁ := L.proper R.iw
            have z₂ := L.proper R.edgeIf
            rw [hw] at z₁
            rw [hf] at z₂
            rcases P 9 with H|H|H|H
            · exact False.elim (z₂ H)
            · exact Or.inl H
            · exact Or.inr H
            · exact False.elim (z₁ H)
          rcases z with hi | hi
          · exact lt_asymm (push L (L.symm R.iw) R.ub (hw.trans hu.symm) hi (J.ne (by decide : (9 : Fin 12) ≠ 1)) o2)
              (push L R.vb (L.symm R.iw) (hv.trans hw.symm) hi.symm (J.ne (by decide : (1 : Fin 12) ≠ 9)) o1)
          · exact lt_asymm (push L R.ca R.edgeIf hi.symm hf.symm (J.ne (by decide : (2 : Fin 12) ≠ 8)) (push L R.vc (L.symm R.iw) (hv.trans hw.symm) hi.symm (J.ne (by decide : (3 : Fin 12) ≠ 9)) o1))
              (push L (L.symm R.fw) R.ua (hw.trans hu.symm) hf (J.ne (by decide : (8 : Fin 12) ≠ 2)) o2)
        · exact lt_asymm (push L (L.symm R.fw) R.ub (hw.trans hu.symm) hf (J.ne (by decide : (8 : Fin 12) ≠ 1)) o2)
            (push L R.vb (L.symm R.fw) (hv.trans hw.symm) hf.symm (J.ne (by decide : (1 : Fin 12) ≠ 8)) o1)
      · have z : L.t (q 10) = L.t (q 1) ∨ L.t (q 10) = L.t (q 3) := by
          have z₁ := L.proper R.da
          have z₂ := L.proper R.du
          rw [hu] at z₂
          rcases P 10 with H|H|H|H
          · exact False.elim (z₁ H)
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₂ H)
        rcases z with hd | hd
        · have z : L.t (q 11) = L.t (q 2) ∨ L.t (q 11) = L.t (q 3) := by
            have z₁ := L.proper R.gu
            have z₂ := L.proper R.gd
            rw [hu] at z₁
            rw [hd] at z₂
            rcases P 11 with H|H|H|H
            · exact Or.inl H
            · exact False.elim (z₂ H)
            · exact Or.inr H
            · exact False.elim (z₁ H)
          rcases z with hg | hg
          · exact lt_asymm (push L R.ba (L.symm R.gd) hd.symm hg.symm (J.ne (by decide : (2 : Fin 12) ≠ 11)) (push L R.vb (L.symm R.du) (hv.trans hu.symm) hd.symm (J.ne (by decide : (1 : Fin 12) ≠ 10)) o0))
              (push L (L.symm R.gu) R.wa (hu.trans hw.symm) hg (J.ne (by decide : (11 : Fin 12) ≠ 2)) o2)
          · exact lt_asymm (push L (L.symm R.gu) R.wc (hu.trans hw.symm) hg (J.ne (by decide : (11 : Fin 12) ≠ 3)) o2)
              (push L R.vc (L.symm R.gu) (hv.trans hu.symm) hg.symm (J.ne (by decide : (3 : Fin 12) ≠ 11)) o0)
        · exact lt_asymm (push L (L.symm R.du) R.wc (hu.trans hw.symm) hd (J.ne (by decide : (10 : Fin 12) ≠ 3)) o2)
            (push L R.vc (L.symm R.du) (hv.trans hu.symm) hd.symm (J.ne (by decide : (3 : Fin 12) ≠ 10)) o0)
    · have z : L.t (q 5) = L.t (q 2) ∨ L.t (q 5) = L.t (q 3) := by
        have z₁ := L.proper R.eb
        have z₂ := L.proper R.ev
        rw [hv] at z₂
        rcases P 5 with H|H|H|H
        · exact Or.inl H
        · exact False.elim (z₁ H)
        · exact Or.inr H
        · exact False.elim (z₂ H)
      rcases z with he | he
      · exact lt_asymm (push L R.wa (L.symm R.ev) (hw.trans hv.symm) he.symm (J.ne (by decide : (2 : Fin 12) ≠ 5)) o1)
          (push L (L.symm R.ev) R.ua (hv.trans hu.symm) he (J.ne (by decide : (5 : Fin 12) ≠ 2)) o0)
      · have z : L.t (q 6) = L.t (q 2) ∨ L.t (q 6) = L.t (q 1) := by
          have z₁ := L.proper R.hv
          have z₂ := L.proper R.he
          rw [hv] at z₁
          rw [he] at z₂
          rcases P 6 with H|H|H|H
          · exact Or.inl H
          · exact Or.inr H
          · exact False.elim (z₂ H)
          · exact False.elim (z₁ H)
        rcases z with hh | hh
        · exact lt_asymm (push L R.wa (L.symm R.hv) (hw.trans hv.symm) hh.symm (J.ne (by decide : (2 : Fin 12) ≠ 6)) o1)
            (push L (L.symm R.hv) R.ua (hv.trans hu.symm) hh (J.ne (by decide : (6 : Fin 12) ≠ 2)) o0)
        · exact lt_asymm (push L R.he (L.symm R.cb) hh he (J.ne (by decide : (5 : Fin 12) ≠ 3)) (push L (L.symm R.hv) R.ub (hv.trans hu.symm) hh (J.ne (by decide : (6 : Fin 12) ≠ 1)) o0))
            (push L R.wc (L.symm R.ev) (hw.trans hv.symm) he.symm (J.ne (by decide : (3 : Fin 12) ≠ 5)) o1)

set_option maxHeartbeats 1700000 in
lemma five {q : Fin 12 → ℕ} (R : Rose L q) (J : Function.Injective q)
    (D : Fin 8) (P : ∀ i, L.t (q i) = L.t (q 2) ∨ L.t (q i) = L.t (q 1) ∨ L.t (q i) = L.t (q 3) ∨ L.t (q i) = D) : False := by
  have z : L.t (q 0) = L.t (q 3) ∨ L.t (q 0) = D := by
    have z₁ := L.proper R.ua
    have z₂ := L.proper R.ub
    rcases P 0 with H|H|H|H
    · exact False.elim (z₁ H)
    · exact False.elim (z₂ H)
    · exact Or.inl H
    · exact Or.inr H
  rcases z with hu | hu
  · have z : L.t (q 4) = L.t (q 2) ∨ L.t (q 4) = D := by
      have z₁ := L.proper R.vb
      have z₂ := L.proper R.vc
      rcases P 4 with H|H|H|H
      · exact Or.inl H
      · exact False.elim (z₁ H)
      · exact False.elim (z₂ H)
      · exact Or.inr H
    rcases z with hv | hv
    · have z : L.t (q 7) = L.t (q 1) ∨ L.t (q 7) = D := by
        have z₁ := L.proper R.wc
        have z₂ := L.proper R.wa
        rcases P 7 with H|H|H|H
        · exact False.elim (z₂ H)
        · exact Or.inl H
        · exact False.elim (z₁ H)
        · exact Or.inr H
      rcases z with hw | hw
      · exact partcab R J D P hu hv hw
      · exact partcaD R J D P hu hv hw
    · have z : L.t (q 7) = L.t (q 1) ∨ L.t (q 7) = D := by
        have z₁ := L.proper R.wc
        have z₂ := L.proper R.wa
        rcases P 7 with H|H|H|H
        · exact False.elim (z₂ H)
        · exact Or.inl H
        · exact False.elim (z₁ H)
        · exact Or.inr H
      rcases z with hw | hw
      · exact partcDb R J D P hu hv hw
      · exact partcDD R J D P hu hv hw
  · have z : L.t (q 4) = L.t (q 2) ∨ L.t (q 4) = D := by
      have z₁ := L.proper R.vb
      have z₂ := L.proper R.vc
      rcases P 4 with H|H|H|H
      · exact Or.inl H
      · exact False.elim (z₁ H)
      · exact False.elim (z₂ H)
      · exact Or.inr H
    rcases z with hv | hv
    · have z : L.t (q 7) = L.t (q 1) ∨ L.t (q 7) = D := by
        have z₁ := L.proper R.wc
        have z₂ := L.proper R.wa
        rcases P 7 with H|H|H|H
        · exact False.elim (z₂ H)
        · exact Or.inl H
        · exact False.elim (z₁ H)
        · exact Or.inr H
      rcases z with hw | hw
      · exact partDab R J D P hu hv hw
      · exact partDaD R J D P hu hv hw
    · have z : L.t (q 7) = L.t (q 1) ∨ L.t (q 7) = D := by
        have z₁ := L.proper R.wc
        have z₂ := L.proper R.wa
        rcases P 7 with H|H|H|H
        · exact False.elim (z₂ H)
        · exact Or.inl H
        · exact False.elim (z₁ H)
        · exact Or.inr H
      rcases z with hw | hw
      · exact partDDb R J D P hu hv hw
      · exact partDDD R J D P hu hv hw

abbrev C := Fin 8

lemma cone_data {n : ℕ} (h : cone.fits L.E a b c n) :
    ∃ q : Fin 12 → ℕ, Function.Injective q ∧ Rose L q ∧ ∀ i, L.E (q i) a ∧ n ≤ q i := by
  refine ⟨fun i => n+i.val, fun i j e => Fin.ext (Nat.add_left_cancel e), ?_, ?_⟩
  · simp only [cone, wing, tip, wedge, fits, count] at h
    rcases h with ⟨_, _, _, ⟨_, _, hu, _, ⟨ha, hb, hc, ⟨_, hd, he, ⟨_, hf, hg,
      ⟨_, hh, hi, _, ⟨_, hj, hk, _⟩, _⟩, _⟩, ⟨_, hl, hm, ⟨_, hn, ho, _,
      ⟨_, hp, hr, _⟩, _⟩, _⟩, _⟩, ⟨_, hs, ht, _, ⟨_, hx, hy, _⟩, _⟩, _⟩, _⟩, _⟩
    exact ⟨L.symm hc, L.symm hu, L.symm hb, he, hd, hf, hg, hh, hi, hk, hj,
      hl, hm, hn, ho, hr, hp, hs, ht, hy, hx⟩
  · simp only [cone, wing, tip, wedge, fits, count] at h
    rcases h with ⟨z0, _, _, ⟨z1, _, _, _, ⟨z2, _, _, ⟨z3, _, _, ⟨z4, _, _,
      ⟨z5, _, _, _, ⟨z6, _, _, _⟩, _⟩, _⟩, ⟨z7, _, _, ⟨z8, _, _, _,
      ⟨z9, _, _, _⟩, _⟩, _⟩, _⟩, ⟨z10, _, _, _, ⟨z11, _, _, _⟩, _⟩, _⟩, _⟩, _⟩
    intro i
    refine ⟨?_, Nat.le_add_right _ _⟩
    fin_cases i <;> assumption

lemma eight (a b c d e f g h : C)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e) (af : a ≠ f) (ag : a ≠ g) (ah : a ≠ h)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (bf : b ≠ f) (bg : b ≠ g) (bh : b ≠ h)
    (cd : c ≠ d) (ce : c ≠ e) (cf : c ≠ f) (cg : c ≠ g) (ch : c ≠ h)
    (de : d ≠ e) (df : d ≠ f) (dg : d ≠ g) (dh : d ≠ h)
    (ef : e ≠ f) (eg : e ≠ g) (eh : e ≠ h)
    (fg : f ≠ g) (fh : f ≠ h) (gh : g ≠ h) (x : C) :
    x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f ∨ x = g ∨ x = h := by
  have s : ({a,b,c,d,e,f,g,h} : Finset C) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [C, Finset.card_insert_of_notMem, *]
  have hh : x ∈ ({a,b,c,d,e,f,g,h} : Finset C) := s.symm ▸ Finset.mem_univ x
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hh

lemma forced {q : Fin 12 → ℕ} (J : Function.Injective q) (R : Rose L q)
    {x y z : C} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ex : ∀ i, L.t (q i) ≠ x) (ey : ∀ i, L.t (q i) ≠ y) (ez : ∀ i, L.t (q i) ≠ z)
    (w : C) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) : ∃ i, L.t (q i) = w := by
  by_contra hn
  have ew : ∀ i, L.t (q i) ≠ w := fun i h => hn ⟨i, h⟩
  by_cases hh : ∃ i, L.t (q i) ≠ L.t (q 2) ∧ L.t (q i) ≠ L.t (q 1) ∧ L.t (q i) ≠ L.t (q 3)
  · obtain ⟨j, ja, jb, jc⟩ := hh
    apply five R J (L.t (q j))
    intro i
    have e := eight _ _ _ _ _ _ _ _ xy xz wx.symm (ex 2).symm (ex 1).symm (ex 3).symm
      (ex j).symm yz wy.symm (ey 2).symm (ey 1).symm (ey 3).symm (ey j).symm
      wz.symm (ez 2).symm (ez 1).symm (ez 3).symm (ez j).symm
      (ew 2).symm (ew 1).symm (ew 3).symm (ew j).symm
      (L.proper R.ba).symm (L.proper R.ca).symm ja.symm (L.proper R.cb).symm
      jb.symm jc.symm (L.t (q i))
    exact (((e.resolve_left (ex i)).resolve_left (ey i)).resolve_left (ez i)).resolve_left (ew i)
  · apply five R J w
    intro i
    by_contra h
    exact hh ⟨i, fun e => h (.inl e), fun e => h (.inr (.inl e)), fun e => h (.inr (.inr (.inl e)))⟩

/-- Classifying a member by its label and whether it has a smaller
member of that label proves the three-occurrence pigeonhole principle. -/
lemma middle {I K : Type} [Fintype I] [Fintype K] (key : I → K) (p : I → ℕ)
    (inj : ∀ i j, key i = key j → p i = p j → i = j)
    (many : Fintype.card (K × Bool) < Fintype.card I) :
    ∃ i j k, key i = key j ∧ key j = key k ∧ p i < p j ∧ p j < p k := by
  classical
  let lo (i : I) := ∃ j, key j = key i ∧ p j < p i
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (key i, decide (lo i))) many
  have h : key i = key j := congrArg Prod.fst eq
  have e : decide (lo i) = decide (lo j) := congrArg Prod.snd eq
  have l : lo i ↔ lo j := by simpa using e
  rcases lt_or_gt_of_ne (fun q => ne (inj i j h q)) with o | o
  · obtain ⟨k,hk,ok⟩ := l.mpr ⟨i,h,o⟩
    exact ⟨k,i,j,hk,h,ok,o⟩
  · obtain ⟨k,hk,ok⟩ := l.mp ⟨j,h.symm,o⟩
    exact ⟨k,j,i,hk,h.symm,ok,o⟩

/-- Inside the interval spanned by two neighbors of a, an edge to
a's track has to end at a itself. -/
lemma lock {u v w : ℕ} (left : L.E u a) (right : L.E v a)
    (h : L.t u = L.t w) (k : L.t w = L.t v)
    (lo : L.p u < L.p w) (hi : L.p w < L.p v)
    (e : L.E w b) (f : L.t b = L.t a) : b = a :=
  L.inj f (le_antisymm (L.mono e right k f hi) (L.mono left e h f.symm lo))

/-- A row of successive insertions on ab, with an attached cone at each
vertex. The row is numbered consecutively before any cone. -/
def row : ℕ → Disk
  | 0 => empty
  | n+1 => fork (row n) (turn cone) empty

lemma row_data {n m i : ℕ} (h : (row m).fits L.E a b c n) (hi : i < m) :
    L.E (n+i) a ∧ L.E (n+i) b ∧ L.E (n+i) (if i = 0 then c else n+i-1) ∧
    ∃ q : Fin 12 → ℕ, Function.Injective q ∧ Rose L q ∧
      ∀ j, L.E (q j) (n+i) ∧ n+i < q j := by
  induction m generalizing c n i with
  | zero => omega
  | succ m ih =>
    rw [row, fits] at h
    rcases h with ⟨ha,hb,hc,hs,hr,_⟩
    cases i with
    | zero =>
      rw [fits] at hr
      obtain ⟨q,J,R,D⟩ := cone_data hr
      exact ⟨ha,hb,hc,q,J,R, fun j => ⟨(D j).1, by have := (D j).2; omega⟩⟩
    | succ i =>
      specialize ih hs (Nat.lt_of_succ_lt_succ hi)
      rw [show n+1+i = n+(i+1) by omega] at ih
      rw [show (if i = 0 then n else n+(i+1)-1) = n+(i+1)-1 by split <;> omega] at ih
      simpa only [Nat.succ_ne_zero, if_false] using ih

def Touch (B : ℕ → Prop) (L : Layout) (v : ℕ) (D : C) (x : ℕ) : Prop :=
  ∃ w, B w ∧ L.E w v ∧ L.t w = D ∧ L.E w x

def Fresh (B : ℕ → Prop) (L : Layout) (v : ℕ) (D : C) (x : ℕ) : Prop :=
  ∃ w z, B w ∧ L.E w v ∧ L.t w = D ∧ L.E w z ∧ L.t z = L.t x ∧ z ≠ x

def Rich (B : ℕ → Prop) (L : Layout) (v x n : ℕ) (D : C) : Prop :=
  (∃ w, n ≤ w ∧ B w ∧ L.E w v ∧ L.t w = D ∧ L.E w x) ∧
  ∀ y, y < n → L.t y ≠ L.t v → L.t y ≠ L.t x → L.t y ≠ D → Fresh B L v D y

lemma rich_row {B : ℕ → Prop} {n : ℕ} (h : (row 34).fits L.E a b c n) (ab : L.t a ≠ L.t b)
    (an : a < n) (bn : b < n) (inside : ∀ i, i < 34 → B (n+i)) (skip : C) : ∃ D, D ≠ skip ∧ Rich B L a b n D := by
  let f (i : Fin 17) := if L.t (n+2*i.val) = skip then 2*i.val+1 else 2*i.val
  have bound (i : Fin 17) : 2*i.val ≤ f i ∧ f i ≤ 2*i.val+1 := by
    unfold f
    split <;> omega
  have dat (i : Fin 17) := row_data (i := f i) h (by have := bound i; omega)
  have avoids (i : Fin 17) : L.t (n+f i) ≠ skip := by
    unfold f
    split
    · rename_i he
      have e := (row_data (i := 2*i.val+1) h (by omega)).2.2.1
      rw [if_neg (by omega), show n+(2*i.val+1)-1 = n+2*i.val by omega] at e
      exact fun eq => L.proper e (eq.trans he.symm)
    · assumption
  obtain ⟨i,j,k,hij,hjk,lo,hi⟩ := middle (fun i => L.t (n+f i)) (fun i => L.p (n+f i))
    (fun i j he hp => by
      apply Fin.ext
      have hpq := L.inj he hp
      have hi := bound i
      have := bound j
      omega) (by simp)
  have here := inside (f j) (by have := bound j; omega)
  refine ⟨_, avoids j, ⟨n+f j, Nat.le_add_right _ _, here, (dat j).1, rfl, (dat j).2.1⟩, ?_⟩
  intro y hy ya yb yd
  obtain ⟨q,J,R,H⟩ := (dat j).2.2.2
  have block (x : ℕ) (l : L.E (n+f i) x) (r : L.E (n+f k) x) (hx : x < n+f j)
      (s : Fin 12) : L.t (q s) ≠ L.t x := by
    intro e
    have hz := lock l r hij hjk lo hi (L.symm (H s).1) e
    have := (H s).2
    omega
  have ax : a < n+f j := by omega
  have bx : b < n+f j := by omega
  obtain ⟨s,hs⟩ := forced J R (L.proper (dat j).1) (L.proper (dat j).2.1) ab
    (fun s => L.proper (H s).1)
    (block a (dat i).1 (dat k).1 ax) (block b (dat i).2.1 (dat k).2.1 bx) (L.t y) yd ya yb
  exact ⟨_,_,here,(dat j).1,rfl,L.symm (H s).1,hs,by have := (H s).2; omega⟩

/-- Three disjoint pairs cannot be placed outside three fixed tracks. -/
lemma crowded {x y z : C} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (P Q R : C → Prop)
    (avail : ∀ D, P D ∨ Q D ∨ R D → D ≠ x ∧ D ≠ y ∧ D ≠ z)
    (f : ∀ d, ∃ D, D ≠ d ∧ P D)
    (g : ∀ d, ∃ D, D ≠ d ∧ Q D)
    (h : ∀ d, ∃ D, D ≠ d ∧ R D) :
    ∃ D, (P D ∧ Q D) ∨ (P D ∧ R D) ∨ (Q D ∧ R D) := by
  by_contra hn
  have pq : ∀ {i j}, P i → Q j → i ≠ j := by
    rintro i j hi hj rfl
    exact hn ⟨i, .inl ⟨hi,hj⟩⟩
  have pr : ∀ {i j}, P i → R j → i ≠ j := by
    rintro i j hi hj rfl
    exact hn ⟨i, .inr (.inl ⟨hi,hj⟩)⟩
  have qr : ∀ {i j}, Q i → R j → i ≠ j := by
    rintro i j hi hj rfl
    exact hn ⟨i, .inr (.inr ⟨hi,hj⟩)⟩
  obtain ⟨a,_,ha⟩ := f x
  obtain ⟨b,ba,hb⟩ := f a
  obtain ⟨c,_,hc⟩ := g x
  obtain ⟨d,dc,hd⟩ := g c
  obtain ⟨e,_,he⟩ := h x
  obtain ⟨r,re,hr⟩ := h e
  obtain ⟨ax,ay,az⟩ := avail a (.inl ha)
  obtain ⟨bx,by',bz⟩ := avail b (.inl hb)
  obtain ⟨cx,cy,cz⟩ := avail c (.inr (.inl hc))
  obtain ⟨dx,dy,dz⟩ := avail d (.inr (.inl hd))
  obtain ⟨ex,ey,ez⟩ := avail e (.inr (.inr he))
  obtain ⟨rx,ry,rz⟩ := avail r (.inr (.inr hr))
  have s := eight x y z a b c d e xy xz ax.symm bx.symm cx.symm dx.symm ex.symm
    yz ay.symm by'.symm cy.symm dy.symm ey.symm az.symm bz.symm cz.symm dz.symm ez.symm
    ba.symm (pq ha hc) (pq ha hd) (pr ha he) (pq hb hc) (pq hb hd) (pr hb he)
    dc.symm (qr hc he) (qr hd he) r
  exact re (((((((s.resolve_left rx).resolve_left ry).resolve_left rz).resolve_left
    (pr ha hr).symm).resolve_left (pr hb hr).symm).resolve_left (qr hc hr).symm).resolve_left
    (qr hd hr).symm)

def Clash (B : ℕ → Prop) (L : Layout) (v o : ℕ) (D : C) : Prop :=
  Touch B L v D o ∧ Fresh B L v D o

def Hit (B : ℕ → Prop) (L : Layout) (a b v : ℕ) : Prop :=
  ∃ D, Clash B L v a D ∨ Clash B L v b D

def gadget := fork (flip (row 34)) empty (row 34)

def spine : ℕ → Disk
  | 0 => empty
  | n+1 => fork (spine n) gadget (flip (row 34))


/-- Each spine vertex has a block of 1327 further vertices. The blocks
are numbered in reverse spine order. -/
def base (n m i : ℕ) := n + m + (m-1-i)*1327
def slot (x w : ℕ) := x ≤ w ∧ w < x+1327

lemma spine_count (m : ℕ) : (spine m).count = m*1328 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [spine, count, ih, show gadget.count = 885 from rfl,
      show (flip (row 34)).count = 442 from rfl]
    omega

lemma spine_data {n m i : ℕ} (h : (spine m).fits L.E a b c n) (hi : i < m) :
    L.E (n+i) a ∧ L.E (n+i) b ∧
    ∃ u, gadget.fits L.E a (n+i) u (base n m i) ∧
      (row 34).fits L.E (n+i) b u (base n m i + 885) := by
  induction m generalizing c n i with
  | zero => omega
  | succ m ih =>
    rw [spine, fits] at h
    rcases h with ⟨ha,hb,_,hs,hg,hr⟩
    cases i with
    | zero =>
      rw [fits] at hr
      rw [spine_count, show gadget.count = 885 from rfl] at hr
      rw [spine_count] at hg
      rw [show base n (m+1) 0 = n+1+m*1328 by unfold base; omega]
      exact ⟨ha,hb,c,hg,hr⟩
    | succ i =>
      rw [show n+i.succ = n+1+i by omega,
          show base n (m+1) (i+1) = base (n+1) m i by unfold base; omega]
      exact ih hs (Nat.lt_of_succ_lt_succ hi)

variable {B : ℕ → Prop}

lemma Rich.touch {v x n : ℕ} {D : C} (h : Rich B L v x n D) : Touch B L v D x := by
  obtain ⟨w,_,hw,e,t,f⟩ := h.1
  exact ⟨w,hw,e,t,f⟩

/-- At a middle vertex of the main spine, all later neighbors must
avoid both original tracks. The three rows give two colors each. -/
lemma collision {v x r s t u : ℕ}
    (ab : L.E a b) (va : L.E v a) (vb : L.E v b) (av : a < v) (bv : b < v)
    (avoid : ∀ w, v < w → L.E w v → L.t w ≠ L.t a ∧ L.t w ≠ L.t b)
    (vx : v < x) (xr : x < r) (vs : v < s) (xt : x < t)
    (xv : L.E x v)
    (f : (row 34).fits L.E v a x r) (g : (row 34).fits L.E v b u s)
    (h : (row 34).fits L.E v x u t)
    (ir : ∀ i, i < 34 → B (r+i)) (is' : ∀ i, i < 34 → B (s+i))
    (it : ∀ i, i < 34 → B (t+i)) : Hit B L a b v := by
  have aux : ∀ {m o D}, v < m → Rich B L v o m D →
      D ≠ L.t v ∧ D ≠ L.t a ∧ D ≠ L.t b := by
    intro m o D vm hh
    obtain ⟨w,mw,_,wv,rfl,_⟩ := hh.1
    exact ⟨L.proper wv, avoid w (lt_of_lt_of_le vm mw) wv⟩
  have dis : ∀ D, Rich B L v a r D ∨ Rich B L v b s D ∨ Rich B L v x t D →
      D ≠ L.t v ∧ D ≠ L.t a ∧ D ≠ L.t b := by
    rintro D (p|p|p)
    · exact aux (by omega) p
    · exact aux vs p
    · exact aux (by omega) p
  obtain ⟨xa,xb⟩ := avoid x vx xv
  obtain ⟨D,hh⟩ := crowded (L.proper va) (L.proper vb) (L.proper ab) _ _ _ dis
    (rich_row f (L.proper va) (by omega) (by omega) ir)
    (rich_row g (L.proper vb) vs (by omega) is')
    (rich_row h (L.proper xv).symm (by omega) xt it)
  refine ⟨D, ?_⟩
  rcases hh with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
  · exact .inl ⟨p.touch, q.2 a (by omega) (L.proper va).symm (L.proper ab)
      (aux vs q).2.1.symm⟩
  · exact .inl ⟨p.touch, q.2 a (by omega) (L.proper va).symm xa.symm
      (aux (by omega) q).2.1.symm⟩
  · exact .inr ⟨p.touch, q.2 b (by omega) (L.proper vb).symm xb.symm
      (aux (by omega) q).2.2.symm⟩

lemma trapped {A F : ℕ → Prop} {l v r o : ℕ} {D : C} (lc : Touch A L l D o)
    (vc : Fresh B L v D o) (rc : Touch F L r D o)
    (ltv : L.t l = L.t v) (vtr : L.t v = L.t r)
    (lpv : L.p l < L.p v) (vpr : L.p v < L.p r)
    (distinct : ∀ w, B w → ¬ A w ∧ ¬ F w) : False := by
  obtain ⟨p,pa,pl,pd,po⟩ := lc
  obtain ⟨q,z,qb,qv,qd,qz,zo,ne⟩ := vc
  obtain ⟨s,sf,sr,sd,so⟩ := rc
  have pq : p ≠ q := by rintro rfl; exact (distinct _ qb).1 pa
  have qs : q ≠ s := by rintro rfl; exact (distinct _ qb).2 sf
  have lq := push L (L.symm pl) (L.symm qv) ltv (pd.trans qd.symm) pq lpv
  have qr := push L (L.symm qv) (L.symm sr) vtr (qd.trans sd.symm) qs vpr
  exact ne (lock po so (pd.trans qd.symm) (qd.trans sd.symm) lq qr qz zo)

lemma disjoint {n m i j w : ℕ} (hi : i < m) (hj : j < m) (ne : i ≠ j)
    (s : slot (base n m i) w) : ¬ slot (base n m j) w := by
  unfold slot base at *
  omega

lemma inside_hit {n m i : ℕ} (h : (spine m).fits L.E a b c n) (hi : i < m)
    (ab : L.E a b) (an : a < n) (bn : b < n)
    (avoid : ∀ w, n+i < w → L.E w (n+i) → L.t w ≠ L.t a ∧ L.t w ≠ L.t b) :
    Hit (slot (base n m i)) L a b (n+i) := by
  obtain ⟨va,vb,u,hg,g⟩ := spine_data h hi
  rw [gadget, fits] at hg
  obtain ⟨_,xv,_,f,_,hh⟩ := hg
  rw [fits] at f
  rw [show (flip (row 34)).count = 442 from rfl, show Disk.empty.count = 0 from rfl] at hh
  have vx : n+i < base n m i := by unfold base; omega
  exact collision ab va vb (by omega) (by omega) avoid vx (by omega) (by omega)
    (by omega) xv f g hh (by unfold slot; intros; omega) (by unfold slot; intros; omega)
    (by unfold slot; intros; omega)

/-- Record the track, whether there is a collision, and if so a choice
of original endpoint and of the colliding color. -/
lemma label (B : ℕ → Prop) (L : Layout) (a b v : ℕ) :
    ∃ d : Bool × Bool × C, (Hit B L a b v ↔ d.1 = true) ∧
      (d.1 = true → Clash B L v (if d.2.1 then a else b) d.2.2) := by
  by_cases h : Hit B L a b v
  · obtain ⟨D,hD|hD⟩ := h
    · exact ⟨(true,true,D),⟨fun _ => rfl, fun _ => ⟨D,.inl hD⟩⟩,fun _ => hD⟩
    · exact ⟨(true,false,D),⟨fun _ => rfl, fun _ => ⟨D,.inr hD⟩⟩,fun _ => hD⟩
  · exact ⟨(false,false,0),by simp [h]⟩

lemma impossible (L : Layout) (ab : L.E 0 1) (h : (spine 513).fits L.E 0 1 2 3) : False := by
  let v (i : Fin 513) := 3+i.val
  let B (i : Fin 513) := slot (base 3 513 i.val)
  choose d good using fun i : Fin 513 => label (B i) L 0 1 (v i)
  obtain ⟨i,j,k,ij,jk,lo,hi⟩ := middle (fun i => (L.t (v i),d i)) (fun i => L.p (v i))
    (fun i j he hp => Fin.ext (Nat.add_left_cancel (L.inj (congrArg Prod.fst he) hp))) (by simp [C])
  have tij : L.t (v i) = L.t (v j) := congrArg Prod.fst ij
  have tjk : L.t (v j) = L.t (v k) := congrArg Prod.fst jk
  have dat (r : Fin 513) : L.E (v r) 0 ∧ L.E (v r) 1 :=
    ⟨(spine_data h r.isLt).1,(spine_data h r.isLt).2.1⟩
  have hit : Hit (B j) L 0 1 (v j) := by
    apply inside_hit h j.isLt ab (by decide) (by decide)
    intro w hw e
    constructor
    · intro f
      have := lock (dat i).1 (dat k).1 tij tjk lo hi (L.symm e) f
      omega
    · intro f
      have := lock (dat i).2 (dat k).2 tij tjk lo hi (L.symm e) f
      omega
  have dj := (good j).1.mp hit
  have di : d i = d j := congrArg Prod.snd ij
  have dk : d k = d j := (congrArg Prod.snd jk).symm
  have left := (good i).2
  have right := (good k).2
  rw [di] at left
  rw [dk] at right
  apply trapped (left dj).1 ((good j).2 dj).2 (right dj).1 tij tjk lo hi
  intro w hw
  have ji : j.val ≠ i.val := fun e => (ne_of_lt lo) (congrArg (fun z => L.p (v z)) (Fin.ext e.symm))
  have jk' : j.val ≠ k.val := fun e => (ne_of_lt hi) (congrArg (fun z => L.p (v z)) (Fin.ext e))
  exact ⟨disjoint j.isLt i.isLt ji hw, disjoint j.isLt k.isLt jk' hw⟩

end NineTracks

open NineTracks in
theorem OMA.solution : type_of% @OMA.S_e_track_number_planar.main := by
  refine ⟨spine 513, ?_⟩
  rintro ⟨L, ab, _, _, h⟩
  exact impossible L ab h


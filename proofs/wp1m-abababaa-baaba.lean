import OMAStatements.S_wp1m_abababaa_baaba
import Mathlib.Data.List.Basic
import Mathlib.Order.WellFounded

/-!
# Normalizing Adian's prefix machine

Source: Cirpons, Mitchell and Smith, WST 2025, Off with the head.
Credit: @thatoneguy006

The prefix simulation and diamond argument are shared with our
wp1m-baaabaaa-aaba proof. Here the normalization argument is different.
Write F for ba and H for a. A completed head can pass either relation
word plus a list of fragments to the next prefix. Safety means closure
under prefixing F and running the marker for aba. We construct an
invariant for the residuals beginning with at least three F's and H.
-/

open OMA.S_wp1m_abababaa_baaba
open OMA.S_wp1m_abababaa_baaba.Letter

namespace PrefixMachine

abbrev Steps := Relation.ReflTransGen Step
abbrev Good := Acc (fun b a => Step a b)

lemma left {a b : Word} (s : Word) (h : Step a b) : Step (s ++ a) (s ++ b) := by
  induction s with
  | nil => exact h
  | cons x s ih => exact .pre x ih

lemma right {a b : Word} (h : Step a b) (s : Word) : Step (a ++ s) (b ++ s) := by
  induction h with
  | take q c v => simpa only [List.append_assoc, List.cons_append] using Step.take q c (v ++ s)
  | emit t v => simpa only [List.append_assoc, List.cons_append] using Step.emit t (v ++ s)
  | pre x _ ih => exact .pre x ih

lemma surround {a b : Word} (h : Steps a b) (l r : Word) :
    Steps (l ++ a ++ r) (l ++ b ++ r) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (right (left l e) r)

def Join (b c : Word) : Prop := b = c ∨ ∃ d, Step b d ∧ Step c d

lemma commute {a b c : Word} (h : Step a b) (k : Step a c) : Join b c := by
  induction h generalizing c with
  | take q t v =>
    cases k with
    | take => exact .inl rfl
    | pre _ g =>
      cases g with
      | pre _ f => exact .inr ⟨_, left (read q t) f, .take ..⟩
  | emit t v =>
    cases k with
    | emit => exact .inl rfl
    | pre _ g => exact .inr ⟨_, left _ g, .emit ..⟩
  | pre x g ih =>
    cases k with
    | take q t v =>
      cases g with
      | pre _ f => exact .inr ⟨_, .take .., left (read q t) f⟩
    | emit t v => exact .inr ⟨_, .emit .., left _ g⟩
    | pre _ f =>
      rcases ih f with e | ⟨d,l,r⟩
      · rw [e]; exact .inl rfl
      · exact .inr ⟨_, .pre _ l, .pre _ r⟩

lemma backwards {a b : Word} (g : Good b) (e : Step a b) : Good a := by
  induction g generalizing a with
  | intro b h ih =>
    constructor
    intro c f
    rcases commute e f with rfl | ⟨d,k,l⟩
    · exact .intro _ h
    · exact ih d k l

def pack (s : List Q) : Word := s.reverse.map mark
def raw (t : List Bool) : Word := t.map plain

def NF (w : Word) : Prop := ∃ t s, Steps w (raw t ++ pack s)

lemma prior {a b} (e : Steps a b) (h : NF b) : NF a := by
  obtain ⟨t,s,h⟩ := h
  exact ⟨t,s,e.trans h⟩

lemma stable (t : List Bool) (s : List Q) : Good (raw t ++ pack s) := by
  have aux (l : List Q) : ∀ w, ¬Step (l.map mark) w := by
    induction l with
    | nil => intro w e; cases e
    | cons a l ih =>
      intro w e
      cases l with
      | nil => cases e with | pre _ e => cases e
      | cons b l => cases e with | pre _ e => exact ih _ e
  constructor
  intro w e
  exfalso
  change Step (raw t ++ pack s) w at e
  induction t generalizing w with
  | nil => exact aux _ _ e
  | cons a t ih => cases e with | pre _ f => exact ih _ f


abbrev State := List Q × List Bool
def showState (s : State) : Word := pack s.1 ++ raw s.2

def tick : State → State
  | (q::s,c::t) =>
    match read q c with
    | [mark d] => (d::s,t)
    | [mark d, mark e] => (e::d::s,t)
    | [full b] => (s, side (!b) ++ t)
    | _ => (s,t)
  | other => other

lemma tick_ok (v : State) : Steps (showState v) (showState (tick v)) := by
  rcases v with ⟨_ | ⟨q,s⟩, _ | ⟨c,t⟩⟩
  · exact .refl
  · exact .refl
  · exact .refl
  have h := left (pack s) (Step.take q c (raw t))
  have j (b : Bool) := left (pack s) (Step.emit b (raw t))
  simp only [showState, pack, raw, List.reverse_cons, List.map_append, List.map_cons,
    List.map_nil, List.append_assoc, List.cons_append, List.nil_append] at *
  cases q <;> cases c <;> simp [tick, OMA.S_wp1m_abababaa_baaba.read, List.append_assoc] at h j ⊢ <;>
    first | exact .single h | exact .tail (.single h) j.2 | exact .tail (.single h) j.1

def run : ℕ → State → State
  | 0, v => v
  | k+1, v => run k (tick v)

lemma runs (v : State) (n : ℕ) : Steps (showState v) (showState (run n v)) := by
  induction n generalizing v with
  | zero => exact .refl
  | succ k ih => exact (tick_ok v).trans (ih _)



abbrev T := List Bool
abbrev PredT := T → Prop
abbrev F := true
abbrev H := false

def enc (w : T) : Word := raw (w.flatMap fun c => if c then [true,false] else [false])

def R (v : Word) (P : PredT) : Prop :=
  (∃ s, Steps v (pack s)) ∨
    ∃ b w, P w ∧ Steps v (raw (side b) ++ enc w)

def Go (q : Q) (w : T) (P : PredT) := R (mark q :: enc w) P
def Back (q : Q) (w : T) (P : PredT) :=
  ∀ b, R (mark q :: (raw (side b) ++ enc w)) P

variable {P U : PredT} {w : T} {q : Q} {v : Word}

lemma R.mono (h : R v P) (k : ∀ u, P u → U u) : R v U := by
  rcases h with h | ⟨b,u,e,l⟩
  · exact .inl h
  · exact .inr ⟨b,u,k u e,l⟩

lemma Go.mono (h : Go q w P) (k : ∀ u, P u → U u) : Go q w U := R.mono h k

lemma R.push (h : R v P) (k : ∀ u, P u → Back q u U) : R (mark q :: v) U := by
  have aux {z} (g : Steps v z) : Steps (mark q :: v) (mark q :: z) := by
    simpa using surround g [mark q] []
  rcases h with ⟨s,h⟩ | ⟨b,u,e,l⟩
  · exact .inl ⟨s ++ [q], by simpa [pack] using aux h⟩
  · rcases k u e b with ⟨s,h⟩ | ⟨c,t,d,h⟩
    · exact .inl ⟨s,(aux l).trans h⟩
    · exact .inr ⟨c,t,d,(aux l).trans h⟩

lemma Go.push {p} (h : Go p w P) (k : ∀ u, P u → Back q u U) :
    R (mark q :: mark p :: enc w) U := R.push h k

lemma Go.nil : Go q [] P := .inl ⟨[q],.refl⟩

lemma trail {z : Word} (e : Steps v z) (l : Word) :
    Steps (v ++ l) (z ++ l) := by
  simpa only [List.nil_append] using surround e [] l

lemma startRun (q : Q) (d : T) (w : T)
    (h : R (showState (run 16 ([q],d)) ++ enc w) P) :
    R (mark q :: (raw d ++ enc w)) P := by
  have l : Steps (mark q :: (raw d ++ enc w)) (showState (run 16 ([q],d)) ++ enc w) :=
    trail (runs ([q],d) 16) (enc w)
  rcases h with ⟨s,g⟩ | ⟨b,u,e,g⟩
  · exact .inl ⟨s,l.trans g⟩
  · exact .inr ⟨b,u,e,l.trans g⟩


lemma iA (h : R (mark .pj :: mark .pj :: mark .pj :: mark .pk :: enc w) P) : Back .pi w P := by
  intro b
  apply startRun .pi (side b) w
  cases b
  · exact h
  · exact h

lemma jA (h : P (F::F::H::w)) : Back .pj w P := by
  intro b
  apply startRun .pj (side b) w
  cases b
  · exact .inr ⟨true, F::F::H::w, h, .refl⟩
  · exact .inr ⟨true, F::F::H::w, h, .refl⟩

lemma jF (h : R (mark .pj :: mark .pj :: enc w) P) : Go .pj (F::w) P :=
  startRun .pj [true,false] w (h)

lemma jH (h : R (mark .pk :: enc w) P) : Go .pj (H::w) P :=
  startRun .pj [false] w (h)

lemma kA (h : P (H::F::w)) : Back .pk w P := by
  intro b
  apply startRun .pk (side b) w
  cases b
  · exact .inr ⟨true, H::F::w, h, .refl⟩
  · exact .inr ⟨true, H::F::w, h, .refl⟩

lemma kF (h : P w) : Go .pk (F::w) P :=
  startRun .pk [true,false] w (.inr ⟨true, w, h, .refl⟩)

lemma kH (h : R (mark .pk :: mark .pm :: enc w) P) : Go .pk (H::w) P :=
  startRun .pk [false] w (h)

lemma lA (h : P (F::F::F::H::w)) : Back .pl w P := by
  intro b
  apply startRun .pl (side b) w
  cases b
  · exact .inr ⟨true, F::F::F::H::w, h, .refl⟩
  · exact .inr ⟨true, F::F::F::H::w, h, .refl⟩

lemma mA (h : R (mark .po :: mark .po :: enc w) P) : Back .pm w P := by
  intro b
  apply startRun .pm (side b) w
  cases b
  · exact h
  · exact h

lemma mF (h : R (mark .po :: enc w) P) : Go .pm (F::w) P :=
  startRun .pm [true,false] w (h)

lemma mH (h : R (mark .pm :: mark .pm :: enc w) P) : Go .pm (H::w) P :=
  startRun .pm [false] w (h)

lemma nA (h : R (mark .ps :: mark .pk :: enc w) P) : Back .pn w P := by
  intro b
  apply startRun .pn (side b) w
  cases b
  · exact h
  · exact h

lemma oA (h : R (mark .pq :: mark .po :: enc w) P) : Back .po w P := by
  intro b
  apply startRun .po (side b) w
  cases b
  · exact h
  · exact h

lemma oF (h : R (mark .pq :: enc w) P) : Go .po (F::w) P :=
  startRun .po [true,false] w (h)

lemma oH (h : R (mark .po :: mark .pm :: enc w) P) : Go .po (H::w) P :=
  startRun .po [false] w (h)

lemma pA (h : R (mark .ps :: mark .pj :: mark .pk :: enc w) P) : Back .pp w P := by
  intro b
  apply startRun .pp (side b) w
  cases b
  · exact h
  · exact h

lemma qA (h : P (F::w)) : Back .pq w P := by
  intro b
  apply startRun .pq (side b) w
  cases b
  · exact .inr ⟨false, F::w, h, .refl⟩
  · exact .inr ⟨false, F::w, h, .refl⟩

lemma qF (h : R (mark .ps :: enc w) P) : Go .pq (F::w) P :=
  startRun .pq [true,false] w (h)

lemma qH (h : R (mark .pq :: mark .pm :: enc w) P) : Go .pq (H::w) P :=
  startRun .pq [false] w (h)

lemma rA (h : R (mark .ps :: mark .pj :: mark .pj :: mark .pk :: enc w) P) : Back .pr w P := by
  intro b
  apply startRun .pr (side b) w
  cases b
  · exact h
  · exact h

lemma sA (h : P (F::F::F::H::w)) : Back .ps w P := by
  intro b
  apply startRun .ps (side b) w
  cases b
  · exact .inr ⟨false, F::F::F::H::w, h, .refl⟩
  · exact .inr ⟨false, F::F::F::H::w, h, .refl⟩

lemma sF (h : R (mark .ps :: mark .pj :: enc w) P) : Go .ps (F::w) P :=
  startRun .ps [true,false] w (h)

lemma sH (h : P w) : Go .ps (H::w) P :=
  startRun .ps [false] w (.inr ⟨false, w, h, .refl⟩)

/-- The greatest class closed under adding ba and processing aba. -/
def Closed (P : PredT) : Prop := ∀ v, P v → P (F::v) ∧ Go .po v P
def Safe (v : T) : Prop := ∃ P, Closed P ∧ P v

lemma safeF (h : Safe w) : Safe (F::w) := by
  obtain ⟨P,e,h⟩ := h
  exact ⟨P,e,(e _ h).1⟩

lemma safeO (h : Safe w) : Go .po w Safe := by
  obtain ⟨P,e,h⟩ := h
  exact (e _ h).2.mono fun v g => ⟨P,e,g⟩

lemma backO (h : Safe w) : Back .po w Safe :=
  oA ((safeO h).push fun _ g => qA (safeF g))

lemma backM (h : Safe w) : Back .pm w Safe :=
  mA ((safeO h).push fun _ g => backO g)

/-- Readiness up to the first H. -/
inductive K : T → Prop where
  | nil : K []
  | f {v : T} : K v → Go .pm (F::v) Safe → K (F::v)
  | h {v : T} : Go .pm v Safe → K (H::v)

lemma K.useM (h : K w) : Go .pm w Safe := by
  cases h with
  | nil => exact Go.nil
  | f _ h => exact h
  | h h => exact mH (h.push fun _ g => backM g)

lemma K.double (h : K w) : K (F::F::H::w) := by
  have a := h.useM
  have b : Go .po (H::w) Safe := oH (a.push fun _ g => backO g)
  have c : Go .pq (H::w) Safe := qH (a.push fun _ g => qA (safeF g))
  exact .f (.f (.h a) (mF b)) (mF (oF c))

inductive RunF : T → Prop where
  | nil : RunF []
  | stop {v : T} : K v → RunF (H::v)
  | more {v : T} : RunF v → RunF (F::v)

lemma runJ (h : RunF w) : Go .pj w K := by
  induction h with
  | nil => exact Go.nil
  | more _ ih => exact jF (ih.push fun _ k => jA k.double)
  | stop k =>
    apply jH
    change Go .pk _ K
    cases k with
    | nil => exact Go.nil
    | f k _ => exact kF k
    | h e => exact kH (e.push fun _ g => kA (.h (mF (safeO g))))

inductive Big : T → Prop where
  | start {v : T} : RunF v → Big (F::F::F::v)

lemma bigSafe (h : Big w) : Safe w := by
  refine ⟨Big,?_,h⟩
  intro v e
  cases e with
  | start r =>
    exact ⟨.start (.more r), oF (qF (sF ((runJ r).push
      fun _ k => sA (.start (.stop k)))))⟩


lemma protect (a : Go .po w Safe) (b : Go .po (F::w) Safe)
    (c : Go .po (F::F::w) Safe) (d : Safe (F::F::F::w)) : Safe w := by
  let L : PredT := fun v => Safe v ∨ v = w ∨ v = F::w ∨ v = F::F::w
  have inc (v : T) (h : Safe v) : L v := Or.inl h
  refine ⟨L,?_,.inr (.inl rfl)⟩
  intro v h
  rcases h with e | rfl | rfl | rfl
  · exact ⟨inc _ (safeF e), (safeO e).mono inc⟩
  · exact ⟨.inr (.inr (.inl rfl)), a.mono inc⟩
  · exact ⟨.inr (.inr (.inr rfl)), b.mono inc⟩
  · exact ⟨inc _ d,c.mono inc⟩

lemma allSafe (v : T) : K v ∧ Safe v := by
  induction v with
  | nil =>
    exact ⟨.nil, protect Go.nil (oF (Go.nil (q := .pq)))
      (oF (qF (Go.nil (q := .ps)))) (bigSafe (.start .nil))⟩
  | cons b v ih =>
    obtain ⟨r,e⟩ := ih
    cases b with
    | true => exact ⟨.f r (mF (safeO e)),safeF e⟩
    | false =>
      have a := r.useM
      exact ⟨.h a, protect (oH (a.push fun _ g => backO g))
        (oF (qH (a.push fun _ g => qA (safeF g))))
        (oF (qF (sH e))) (bigSafe (.start (.stop r)))⟩


def AnyT : PredT := fun _ => True

lemma anyK (w : T) : Go .pk w AnyT := by
  cases w with
  | nil => exact Go.nil
  | cons b v =>
    cases b
    · exact kH ((allSafe v).1.useM.push fun _ _ => kA trivial)
    · exact kF trivial

lemma anyBack (q : Q) (w : T) : Back q w AnyT := by
  have t := (allSafe w).2
  have jj := (anyK w).push (q := .pj) (U := AnyT) fun _ _ => jA trivial
  have jjj := jj.push (q := .pj) (U := AnyT) fun _ _ => jA trivial
  cases q with
  | pi => exact iA (jjj.push fun _ _ => jA trivial)
  | pj => exact jA trivial
  | pk => exact kA trivial
  | pl => exact lA trivial
  | pm => exact fun b => (backM t b).mono fun _ _ => trivial
  | pn => exact nA ((anyK w).push fun _ _ => sA trivial)
  | po => exact fun b => (backO t b).mono fun _ _ => trivial
  | pp => exact pA (jj.push fun _ _ => sA trivial)
  | pq => exact qA trivial
  | pr => exact rA (jjj.push fun _ _ => sA trivial)
  | ps => exact sA trivial

lemma side_ok (s : List Q) (b : Bool) : NF (pack s ++ raw (side b)) := by
  have aux (l : List Q) : R (l.map mark ++ raw (side b)) AnyT := by
    induction l with
    | nil => exact .inr ⟨b,[],trivial,by simp [enc,raw]; exact .refl⟩
    | cons a l ih => exact ih.push fun u _ => anyBack a u
  rcases aux s.reverse with ⟨r,e⟩ | ⟨c,w,_,e⟩
  · exact ⟨[],r,e⟩
  · refine ⟨side c ++ w.flatMap (fun x => if x then [true,false] else [false]),[],?_⟩
    simpa [raw,enc,pack] using e


lemma newLetter (s : List Q) (a : Letter) : NF (pack s ++ [a]) := by
  have bare (l : List Q) : NF (pack l) := ⟨[],l,.refl⟩
  cases a with
  | mark q => simpa [pack] using bare (q::s)
  | full b => exact prior (.single (left (pack s) (.emit b []))) (by
      simpa [raw] using side_ok s (!b))
  | plain c =>
    cases s with
    | nil => exact ⟨[c],[],.refl⟩
    | cons q s =>
      have simple (l : List Q) : NF (showState (l,[])) := by
        simpa [showState,raw] using bare l
      apply prior (tick_ok (q::s,[c]))
      cases q <;> cases c <;>
        first | exact simple _ | exact side_ok s true | exact side_ok s false

lemma extend {v : Word} (e : NF v) (a : Letter) : NF (v ++ [a]) := by
  obtain ⟨t,s,h⟩ := e
  obtain ⟨u,r,g⟩ := newLetter s a
  refine ⟨t ++ u,r,?_⟩
  have h' := surround h [] [a]
  have g' := surround g (raw t) []
  simp only [List.nil_append, List.append_nil, List.append_assoc] at h' g'
  simpa only [raw, List.map_append, List.append_assoc] using h'.trans g'

lemma every (v : Word) : Good v := by
  have h : NF v := by
    have aux (w l : Word) (e : NF l) : NF (l ++ w) := by
      induction w generalizing l with
      | nil => simpa only [List.append_nil]
      | cons a w ih =>
        simpa only [List.append_assoc, List.singleton_append] using ih _ (extend e a)
    exact aux v [] ⟨[],[],.refl⟩
  obtain ⟨t,s,p⟩ := h
  have close {a b : Word} (e : Steps a b) : Good b → Good a := by
    induction e with
    | refl => exact id
    | tail _ f ih => exact fun g => ih (backwards g f)
  exact close p (stable t s)

end PrefixMachine

theorem OMA.solution : type_of% @OMA.S_wp1m_abababaa_baaba.main := by
  rintro ⟨f,h⟩
  have stop (v : Word) (e : PrefixMachine.Good v) : ∀ k, f k = v → False := by
    induction e with
    | intro v _ ih =>
      rintro k rfl
      exact ih (f (k+1)) (h k) _ rfl
  exact stop _ (PrefixMachine.every (f 0)) 0 rfl


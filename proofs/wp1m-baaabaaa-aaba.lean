import OMAStatements.S_wp1m_baaabaaa_aaba
import Mathlib.Data.List.Shortlex
import Mathlib.Order.WellFounded

/-!
# Normalizing Adian's prefix machine

Source: Cirpons, Mitchell and Smith, WST 2025, Off with the head.
Credit: @thatoneguy006

Disjoint steps commute in a single step, so it suffices to normalize.
Append one letter to a normal word. The only hard case is a completed
prefix emitting its opposite word. Tokenize the unmarked input into
whole sides and the fragments aba, ba, aa. The separator aa in the
input and the stack markers aa and baaa divide the machine into blocks.
Rank their weights by shortlex from right to left. The prefixes a and
baa shield the stack below them when a whole side is pending.
-/

open OMA.S_wp1m_baaabaaa_aaba
open OMA.S_wp1m_baaabaaa_aaba.Letter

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
  cases q <;> cases c <;> simp [tick, OMA.S_wp1m_baaabaaa_aaba.read, List.append_assoc] at h j ⊢ <;>
    first | exact .single h | exact .tail (.single h) j.2 | exact .tail (.single h) j.1

def run : ℕ → State → State
  | 0, v => v
  | k+1, v => run k (tick v)

lemma runs (v : State) (n : ℕ) : Steps (showState v) (showState (run n v)) := by
  induction n generalizing v with
  | zero => exact .refl
  | succ k ih => exact (tick_ok v).trans (ih _)


inductive Token where
  | A | B | C | F | E
  deriving DecidableEq

open Token

def letters : Token → List Bool
  | A => side false
  | B => side true
  | C => [false,true,false]
  | F => [true,false]
  | E => [false,false]

def unpack (ts : List Token) := ts.flatMap letters

def ready (q : Q) (t : Token) : Bool :=
  match t, q with
  | A, _ | B, _ | _, .x | _, .y | _, .z | _, .u => true
  | _, _ => false

/-- Result of running one token against one prefix, top of stack first. -/
def act (q : Q) (t : Token) : List Q × List Token :=
  match t, q with
  | C, .x => ([.x,.r], [])
  | C, .y => ([.x,.w], [])
  | C, .z | C, .u => ([.x,.i,q], [])
  | F, .x | F, .y => ([.x,q], [])
  | F, .z => ([.y], [])
  | F, .u => ([], [B])
  | E, .x => ([.z], [])
  | E, .y => ([], [A])
  | E, .z | E, .u => ([.u,q], [])
  | _, .i => ([.x,.i,.u], [])
  | _, .u => ([], [B,A,E])
  | _, .n => ([], [B,C])
  | _, .o => ([.x,.r], [])
  | _, .x => ([.y], [])
  | _, .r => ([.x,.i,.z], [])
  | _, .z => ([], [A,F,E])
  | _, .p => ([.x,.w], [])
  | _, .y => ([], [A,F])
  | _, .w => ([], [A,C])

set_option maxHeartbeats 1500000 in
lemma act_ok (q : Q) (t : Token) (h : ready q t = true) :
    run 12 ([q], letters t) = ((act q t).1, unpack (act q t).2) := by
  cases t <;> cases q <;> first | rfl | contradiction

def tape (s : List Q) (ts : List Token) := pack s ++ raw (unpack ts)

lemma advance (q : Q) (t : Token) (s : List Q) (ts : List Token) (h : ready q t = true) :
    Steps (tape (q::s) (t::ts)) (tape ((act q t).1 ++ s) ((act q t).2 ++ ts)) := by
  have e := runs ([q], letters t) 12
  rw [act_ok q t h] at e
  have g := surround e (pack s) (raw (unpack ts))
  simpa [showState, tape, pack, raw, unpack, List.append_assoc] using g


abbrev Score := ℕ × List ℕ
def view (v : Score) := v.1 :: v.2
def Below (v w : Score) := List.Shortlex (· < ·) (view v) (view w)

def bump (d : ℕ) (v : Score) : Score := (v.1+d, v.2)
def splitAt (d : ℕ) (v : Score) : Score := (d, view v)

def put (v : Score) : Token → Score
  | A | B => bump 5 v
  | F | C => bump 2 v
  | E => splitAt 1 v

def stack : List Q → Score
  | [] | .i::_ | .r::_ => (0,[])
  | .z::s | .u::s => splitAt 0 (stack s)
  | .x::s => bump 1 (stack s)
  | .y::s => bump 4 (stack s)
  | .w::s => bump 3 (stack s)
  | _::s => bump 5 (stack s)

lemma belowBump (d : ℕ) {v w} (h : Below v w) : Below (bump d v) (bump d w) := by
  rcases v with ⟨a,x⟩
  rcases w with ⟨b,y⟩
  simp only [Below, bump, view, List.shortlex_def, List.length_cons] at h ⊢
  rcases h with h | ⟨l,h⟩
  · exact .inl h
  right
  refine ⟨l, ?_⟩
  cases h with
  | rel lt => exact .rel (Nat.add_lt_add_right lt d)
  | cons e => exact .cons e

lemma belowFold (ts : List Token) {v w} (h : Below v w) :
    Below (ts.foldl put v) (ts.foldl put w) := by
  induction ts generalizing v w with
  | nil => exact h
  | cons t ts ih =>
    apply ih
    cases t
    · exact belowBump _ h
    · exact belowBump _ h
    · exact belowBump _ h
    · exact belowBump _ h
    · exact List.Shortlex.cons h

def score (s : List Q) (ts : List Token) := view (ts.foldl put (stack s))

set_option maxHeartbeats 2000000 in
lemma cheaper (q : Q) (t : Token) (s : List Q) (ts : List Token) (h : ready q t = true) :
    List.Shortlex (· < ·)
      (score ((act q t).1 ++ s) ((act q t).2 ++ ts)) (score (q::s) (t::ts)) := by
  unfold score
  rw [List.foldl_append, List.foldl_cons]
  apply belowFold
  cases t <;> cases q <;> first
    | contradiction
    | (simp only [act, List.cons_append, List.nil_append, List.foldl_cons,
        List.foldl_nil, stack, put, bump, splitAt, Below, view,
        List.shortlex_def, List.length_cons, List.length_nil]
       first
       | (left; omega)
       | (right; exact ⟨trivial, .rel (by omega)⟩)
       | (by_cases e : (stack s).2.length = 0
          · exact .inr ⟨by omega, .rel (by omega)⟩
          · left; omega))


def Valid : List Q → List Token → Prop
  | q::_, t::_ => ready q t = true
  | _, _ => True

lemma keep (q : Q) (t : Token) (s : List Q) (ts : List Token) (h : ready q t = true) :
    Valid ((act q t).1 ++ s) ((act q t).2 ++ ts) := by
  have ha (u : List Token) : Valid s (A::u) := by cases s <;> simp [Valid, ready]
  have hb (u : List Token) : Valid s (B::u) := by cases s <;> simp [Valid, ready]
  have done (a : Q) (v : List Q) (e : ∀ t, ready a t = true) :
      Valid (a::v) ts := by cases ts with
    | nil => trivial
    | cons t _ => exact e t
  cases t <;> cases q <;>
    first | contradiction | exact ha _ | exact hb _ | (apply done; intro j; cases j <;> rfl)

lemma normalize (s : List Q) (ts : List Token) (v : Valid s ts) : NF (tape s ts) := by
  suffices ∀ k : List ℕ, ∀ a b, score a b = k → Valid a b → NF (tape a b) from
    this _ s ts rfl v
  intro k
  induction k using (List.Shortlex.wf (Nat.lt_wfRel.wf)).induction with
  | h k ih =>
    rintro (_ | ⟨q,a⟩) (_ | ⟨t,b⟩) rfl hv
    · exact ⟨[],[],.refl⟩
    · exact ⟨unpack (t::b), [], by simp [tape, pack]; exact .refl⟩
    · exact ⟨[],q::a, by simp [tape, unpack, raw]; exact .refl⟩
    · exact prior (advance q t a b hv)
        (ih _ (cheaper q t a b hv) _ _ rfl (keep q t a b hv))


lemma side_ok (s : List Q) (b : Bool) : NF (pack s ++ raw (side b)) := by
  cases b
  · exact normalize s [A] (by cases s <;> simp [Valid, ready])
  · exact normalize s [B] (by cases s <;> simp [Valid, ready])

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

theorem OMA.solution : type_of% @OMA.S_wp1m_baaabaaa_aaba.main := by
  rintro ⟨f,h⟩
  have stop (v : Word) (e : PrefixMachine.Good v) : ∀ k, f k = v → False := by
    induction e with
    | intro v _ ih =>
      rintro k rfl
      exact ih (f (k+1)) (h k) _ rfl
  exact stop _ (PrefixMachine.every (f 0)) 0 rfl

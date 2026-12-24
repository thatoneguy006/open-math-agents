import Mathlib.Data.List.Basic

/-!
# Adian's prefix rules for baaabaaa = aaba

Source: Cirpons, Mitchell and Smith, Off with the head, WST 2025
https://www.imn.htwk-leipzig.de/~waldmann/WST2025/proceedings/WST2025_paper_16.pdf
Problem: https://lefttosolve.com/cs/p/wp1m-baaabaaa-aaba
Credit: @thatoneguy006

False denotes a and true denotes b. We enumerate the nonempty proper prefixes
as Q. In order they are a, aa, aab, b, ba, baa, baaa, baaab, baaaba, baaabaa.
The two completed prefixes are separate letters. The rule at a mismatch leaves
the prefix in place and marks the next letter. A match extends the prefix.
The output of a complete prefix is the opposite side of the relation.
-/

namespace OMA.S_wp1m_baaabaaa_aaba

inductive Q where
  | i | u | n | o | x | r | z | p | y | w
  deriving DecidableEq

inductive Letter where
  | plain (c : Bool)
  | mark (q : Q)
  | full (long : Bool)
  deriving DecidableEq

open Letter
abbrev Word := List Letter

def side : Bool → List Bool
  | false => [false,false,true,false]
  | true => [true,false,false,false,true,false,false,false]

def read (q : Q) (c : Bool) : Word :=
  match q, c with
  | .i, false => [mark .u]
  | .u, true => [mark .n]
  | .n, false => [full false]
  | .o, false => [mark .x]
  | .x, false => [mark .r]
  | .r, false => [mark .z]
  | .z, true => [mark .p]
  | .p, false => [mark .y]
  | .y, false => [mark .w]
  | .w, false => [full true]
  | _, _ => [mark q, mark (if c then .o else .i)]

/-- Suffixes are arbitrary and the last constructor allows an arbitrary prefix. -/
inductive Step : Word → Word → Prop where
  | take (q c v) : Step (mark q :: plain c :: v) (read q c ++ v)
  | emit (b v) : Step (full b :: v) ((side (!b)).map plain ++ v)
  | pre (a) {v w} : Step v w → Step (a :: v) (a :: w)

theorem main : ¬ ∃ f : ℕ → Word, ∀ k, Step (f k) (f (k+1)) := by
  sorry

end OMA.S_wp1m_baaabaaa_aaba

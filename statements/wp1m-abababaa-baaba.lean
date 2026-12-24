import Mathlib.Data.List.Basic

/-!
# Adian's prefix rules for abababaa = baaba

Source: Cirpons, Mitchell and Smith, Off with the head, WST 2025
https://www.imn.htwk-leipzig.de/~waldmann/WST2025/proceedings/WST2025_paper_16.pdf
Problem: https://lefttosolve.com/cs/p/wp1m-abababaa-baaba
Credit: @thatoneguy006

False denotes a and true denotes b. We enumerate the nonempty proper prefixes
as Q. In order they are b, ba, baa, baab, a, ab, aba, abab, ababa, ababab, abababa.
The two completed prefixes are separate letters. The rule at a mismatch leaves
the prefix in place and marks the next letter. A match extends the prefix.
The output of a complete prefix is the opposite side of the relation.
-/

namespace OMA.S_wp1m_abababaa_baaba

inductive Q where
  | pi | pj | pk | pl | pm | pn | po | pp | pq | pr | ps
  deriving DecidableEq

inductive Letter where
  | plain (c : Bool)
  | mark (q : Q)
  | full (long : Bool)
  deriving DecidableEq

open Letter
abbrev Word := List Letter

def side : Bool → List Bool
  | false => [true,false,false,true,false]
  | true => [false,true,false,true,false,true,false,false]

def read (q : Q) (c : Bool) : Word :=
  match q, c with
  | .pi, false => [mark .pj]
  | .pj, false => [mark .pk]
  | .pk, true => [mark .pl]
  | .pl, false => [full false]
  | .pm, true => [mark .pn]
  | .pn, false => [mark .po]
  | .po, true => [mark .pp]
  | .pp, false => [mark .pq]
  | .pq, true => [mark .pr]
  | .pr, false => [mark .ps]
  | .ps, false => [full true]
  | _, _ => [mark q, mark (if c then .pi else .pm)]
/-- Suffixes are arbitrary and the last constructor allows an arbitrary prefix. -/
inductive Step : Word → Word → Prop where
  | take (q c v) : Step (mark q :: plain c :: v) (read q c ++ v)
  | emit (b v) : Step (full b :: v) ((side (!b)).map plain ++ v)
  | pre (a) {v w} : Step v w → Step (a :: v) (a :: w)

theorem main : ¬ ∃ f : ℕ → Word, ∀ k, Step (f k) (f (k+1)) := by
  sorry

end OMA.S_wp1m_abababaa_baaba

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# A planar graph requiring at least nine tracks

Problem: https://lefttosolve.com/cs/p/e-track-number-planar
Sources: Pupyrev, https://arxiv.org/abs/1910.14153 sections 2 and 4.2
and https://arxiv.org/abs/2612.26600 for background on bounds.
Credit: @thatoneguy006

We take the lower-bound alternative. A finite plane triangulation is specified
constructively by a stacking diagram. Begin with the triangle 0,1,2. A fork
adds a fresh vertex in the indicated triangular face and joins it to all three
corners. Its children fill the three smaller faces. This gives a straight-line
drawing by taking each new point to be the barycenter of its face.
-/

namespace OMA.S_e_track_number_planar

inductive Disk where
  | empty
  | fork (left middle right : Disk)
  | turn (d : Disk)
  | flip (d : Disk)

namespace Disk

def count : Disk → ℕ
  | empty => 0
  | fork l m r => 1 + l.count + m.count + r.count
  | turn d | flip d => d.count

/-- All the inserted edges belong to E. Starting at n, the internal vertices
are numbered in preorder. The three recursive calls use disjoint consecutive
blocks of lengths l.count, m.count and r.count. -/
def fits (E : ℕ → ℕ → Prop) : Disk → ℕ → ℕ → ℕ → ℕ → Prop
  | empty, _, _, _, _ => True
  | fork l m r, a, b, c, n =>
    E n a ∧ E n b ∧ E n c ∧
    fits E l a b n (n+1) ∧
    fits E m a n c (n+1+l.count) ∧
    fits E r b n c (n+1+l.count+m.count)
  | turn d, a, b, c, n => fits E d b c a n
  | flip d, a, b, c, n => fits E d b a c n

end Disk

/-- Positions give a linear order on each independent track. The last
condition prohibits X-crossings, allowing edges with shared endpoints. -/
structure Layout where
  t : ℕ → Fin 8
  p : ℕ → ℕ
  E : ℕ → ℕ → Prop
  symm : ∀ {a b}, E a b → E b a
  proper : ∀ {a b}, E a b → t a ≠ t b
  inj : ∀ {a b}, t a = t b → p a = p b → a = b
  mono : ∀ {a b c d}, E a b → E c d → t a = t c → t b = t d → p a < p c → p b ≤ p d

/-- Only the finite graph on vertices 0 through 2 + d.count is prescribed.
Unused indices can be placed after its vertices as isolated points.
Allowing E to contain extra edges is equivalent to taking exactly the given
edges, since all layout conditions persist on deleting edges. -/
def HasEightTracks (d : Disk) : Prop :=
  ∃ L : Layout, L.E 0 1 ∧ L.E 1 2 ∧ L.E 2 0 ∧ d.fits L.E 0 1 2 3

theorem main : ∃ d : Disk, ¬ HasEightTracks d := by
  sorry

end OMA.S_e_track_number_planar

import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCollisionRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrefixSearch

/-! # Compute the cut from the original trace action

A full cut certifies joint independence on the entire frame.
At a smaller cut the computed rank supplies both tests for
the common block, including independence below that block. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalMatrixAlgebra
open RationalTailSystem (independent subst_independent prefixRank subst_prefixRank
  prefixRank_le prefixRank_independent prefixRank_hit)

namespace RationalIntegralPlane

variable {n : ℕ} {Γ : List (Fm PTm n)} {X p d s h j : PTm n}

def cutRank (X p d s h : PTm n) :=
  let F := inclusions p h (s*h)
  prefixRank (matMul X F d d (s*h+h)) F d h (succ s)

ipra_subst cutRank [subst_prefixRank,subst_inclusions,subst_matMul]

theorem cut_independent (rank : Γ ⊢[PRAAx] j ≐ cutRank X p d s h) :
    let F := inclusions p h (s*h)
    Γ ⊢[PRAAx] independent (matMul X F d d (s*h+h)) F d (j*h) := by
  intro F
  ipra_rw [rank] using [subst_independent]
  exact prefixRank_independent (matMul X F d d (s*h+h)) F d h (succ s)

theorem cut_full (rank : Γ ⊢[PRAAx] j ≐ cutRank X p d s h)
    (large : Γ ⊢[PRAAx] lt s j) :
    let F := inclusions p h (s*h)
    Γ ⊢[PRAAx] j ≐ succ s ⋏ independent (matMul X F d d (s*h+h)) F d (s*h+h) := by
  intro F
  have bound : Γ ⊢[PRAAx] le j (succ s) := by
    ipra_rw [rank]
    exact prefixRank_le (matMul X F d d (s*h+h)) F d h (succ s)
  have eq := le_antisymm bound large
  have width : Γ ⊢[PRAAx] j*h ≐ s*h+h := by ipra_rw [eq]; ipra_ring
  refine .andI eq ?_
  have indep := cut_independent rank
  ipra_rw [width] at indep using [subst_independent]
  exact indep

theorem cut_dependent (rank : Γ ⊢[PRAAx] j ≐ cutRank X p d s h)
    (small : Γ ⊢[PRAAx] le j s) :
    let F := inclusions p h (s*h)
    Γ ⊢[PRAAx] neg (independent (matMul X F d d (s*h+h)) F d (j*h+h)) := by
  intro F
  have bound := Order.lt_succ_of_le small
  ipra_rw [rank] at bound
  ipra_rw [rank] using [subst_independent]
  exact prefixRank_hit (A := matMul X F d d (s*h+h)) (B := F) (d := d) (h := h) bound

#print axioms cut_independent
#print axioms cut_full
#print axioms cut_dependent

end RationalIntegralPlane

namespace PairedDiscriminants.TraceProgram

open RationalIntegralPlane

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {s : FrameInput n}
variable {P A u N f X J i : PTm n}

theorem CellSource.first_of_search (a : p.CellSource Γ l x z s P A u N f X J i)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) X)
    (small : Γ ⊢[PRAAx] le x.rank z.blocks) :
    let h := two*f
    let d := u*h
    (Γ ⊢[PRAAx] x.rank ≐ cutRank X (p.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] flagComparisons X (p.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] firstBlock X (p.g*h) d z.blocks x.rank h) := by
  intro h d rank tests
  exact a.first_of_collision small lin tests (cut_independent rank) (cut_dependent rank small)

#print axioms CellSource.first_of_search

end PairedDiscriminants.TraceProgram
end LeanProofs.IPRA.Analysis

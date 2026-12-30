import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCommutation

/-! # Scaled transposes of tuple tables commute with the regular action

Transposition exchanges the two simultaneous permutations of the
table. Both act by the same translation, so invariance is preserved. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalTranslatedRank

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalCyclicAction (commute_congr commute_scale)
open RationalMatrixAlgebra (matEq_symm subst_matEq subst_matMul)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixTraceAndProjectors (transpose_scaleMat)
open RationalPermutationMatrix (transpose_invariantRect inverse_intertwines)
open RationalProjectedEnergy (preserves)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

theorem tuple_preserves_scaled_transpose (c : PTm 2) (d f x s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) :
    let N := Tuple.total p d f
    Γ ⊢[PRAAx] preserves tupleAction (transpose (scaleMat s (tupleTable c p d f x) N N) N N)
      N N (pairT N (Tuple.args p d f)) := by
  dsimp only [preserves]
  ipra_enter [hg] with [hp] using [subst_matEq,subst_matMul,subst_inst2,subst_transpose,
    subst_scaleMat,subst_tupleTable,Tuple.subst_total,Tuple.subst_args,subst_pairT]
  ipra_rw* [tuple_action_at] using [subst_matEq,subst_matMul]
  ipra_scope g sh Δ shifting [x,s]
  have perm := Tuple.permutes_ranks hp hg
  have h := inverse_intertwines perm perm
    (transpose_invariantRect perm perm (tuple_invariant c x' hp hg))
  exact matEq_symm (commute_congr (transpose_scaleMat s' _ _ _) (commute_scale s' h))

#print axioms tuple_preserves_scaled_transpose

end LeanProofs.IPRA.Analysis.RationalTranslatedRank

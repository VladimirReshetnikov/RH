import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelActionProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSpanDeterminant

/-! # Determinant transfer for a pair of regular kernels

A central idempotent on the regular representation gives projections
on both isometric actions. Their restricted determinants agree if the
trace differences through the first restricted dimension come from
rows of a common annihilator on the regular representation. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total total_pos permutation)
open RationalArgmin (rationalEq)
open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (selectedRank isometries idempotent subst_idempotent
  imageOperator restricted_idempotent)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixAverages (traceDifferenceRows determinant_of_rows)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)
open Regular (central kernel_row symmetric_of_central)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {q p d f G H m r x y S k A B : PTm n} {U V : PTm 2}

def pairProjection (D J : ProjectionData n) (U : PTm 2) (m N x : PTm n) :=
  matMul (D.goodProjection U m N x) (J.goodProjection U m N x) m m m

theorem determinant_of_pair_rows (D J : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : let N := total q p d f
          let u := args q p d f
          Γ ⊢[PRAAx] central (D.pairCoeff J) N u (D.pairArg J N u))
    (idem : let N := total q p d f
            Γ ⊢[PRAAx] idempotent (D.regularProduct J N (args q p d f)) (one*N))
    (kill : let N := total q p d f
            Γ ⊢[PRAAx] matEq (matMul S (D.regularProduct J N (args q p d f)) k N N) (zeroMat k N) k N)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m x)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) (permutation true)
      (total q p d f) m x (args q p d f))
    (op : Γ ⊢[PRAAx] preserves U A (total q p d f) m x)
    (hs : Γ ⊢[PRAAx] symmetric H r) (hpiv : Γ ⊢[PRAAx] positivePivots H r)
    (iso' : Γ ⊢[PRAAx] isometries V H (total q p d f) r y)
    (act' : Γ ⊢[PRAAx] leftAction V (permutation false) (permutation true)
      (total q p d f) r y (args q p d f))
    (op' : Γ ⊢[PRAAx] preserves V B (total q p d f) r y)
    (diff : let N := total q p d f
            Γ ⊢[PRAAx] traceDifferenceRows U V N A B m r x y S k
              (selectedRank G (D.pairProjection J U m N x) m m)) :
    let N := total q p d f
    let P := D.pairProjection J U m N x
    let Q := D.pairProjection J V r N y
    let a := selectedRank G P m m
    let b := selectedRank H Q r r
    Γ ⊢[PRAAx] a ≐ b ⋏ rationalEq (determinant (imageOperator G P A m) a)
      (determinant (imageOperator H Q B r) b) := by
  have left := restricted_idempotent gs gp (D.pair_action_idempotent J hq hp gs gp iso act idem)
    (D.commute_pair_action J op)
  have right := restricted_idempotent hs hpiv (D.pair_action_idempotent J hq hp hs hpiv iso' act' idem)
    (D.commute_pair_action J op')
  dsimp only at idem
  ipra_rw [one_mul] at idem using [subst_idempotent]
  exact determinant_of_rows (total_pos d f hq hp)
    (kernel_row (D.pairCoeff J) d f (D.pairArg J (total q p d f) (args q p d f)) hq hp)
    (D.pair_action J hq hp gs gp iso act) (D.pair_action J hq hp hs hpiv iso' act')
    (symmetric_of_central hq hp hc idem) kill diff left right

#print axioms determinant_of_pair_rows

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData

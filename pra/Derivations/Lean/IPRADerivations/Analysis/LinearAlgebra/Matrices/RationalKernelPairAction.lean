import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCharacter
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSeedProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedProjection

/-! # Acting by a pair of retained kernels

The product of the two good projections acts by convolution of the
retained coefficients. For projections built from seeds this convolution
is central. Neither identity requires moment estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total total_pos permutation permutation_zero)
open RationalIndependentColumns (isometries)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted weighted_complement weighted_product)
open RationalSymmetricFactorization (symmetric positivePivots)
open Regular (central central_convolution central_delta central_difference)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f G m x : PTm n} {U : PTm 2}

theorem pair_action (D J : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m x)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) (permutation true)
      (total q p d f) m x (args q p d f)) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] matEq (matMul (D.goodProjection U m N x) (J.goodProjection U m N x) m m m)
      (weighted (D.pairCoeff J) U N (D.pairArg J N u) x m) m m := by
  intro N u
  have pos := total_pos d f hq hp
  have origin := action_origin gs gp iso act pos (permutation_zero hq hp pos)
  have keep_action (K : ProjectionData n) :
      Γ ⊢[PRAAx] matEq (K.goodProjection U m N x) (weighted K.keep U N K.coeffArg x m) m m :=
    weighted_complement pos origin (K.good_complement U m N x)
  exact matEq_trans (matEq_matMul (keep_action D) (keep_action J))
    (weighted_product D.keep J.keep D.coeffArg J.coeffArg act)

theorem fromSeeds_pair_central (D J : ProjectionData n) (W j Y k d f : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    let K := D.fromSeeds W j N u
    let L := J.fromSeeds Y k N u
    Γ ⊢[PRAAx] central (K.pairCoeff L) N u (K.pairArg L N u) := by
  intro N u K L
  exact central_convolution hq hp
    (central_difference (central_delta d f K.coeffArg hq hp) (D.fromSeeds_central W j d f hq hp))
    (central_difference (central_delta d f L.coeffArg hq hp) (J.fromSeeds_central Y k d f hq hp))

#print axioms pair_action
#print axioms fromSeeds_pair_central

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData

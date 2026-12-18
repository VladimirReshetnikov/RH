import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOrbitRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInterleaveAction

/-! # A Gaussian orbit moment for two copies of the regular action

Estimate the complex compression at the original dimension. Interleaving
identifies the two-copy real action with the doubled permutation action. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total args permutation total_pos)
open GaussianMatrixEnergy (realified rankBound singleBound_of_rankBound)
open RationalIdentityMetric (sym pivots)
open RationalKroneckerProduct (matKron_id symmetric_matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPermutationMatrix (shuffle shuffle_gram)
open RationalPositiveDefiniteEquivalence (positivePivots_matKron)
open RationalRealification (doubleMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f N W B s v b : PTm n}

def gaussianBound (W N s v b w : PTm n) :=
  let P := pointAction (permutation true)
  rankBound P (identityMat N) W N N s v b (pairT N w)

theorem double_gram (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] matEq (metricGram (doubleMetric (identityMat N) N) (shuffle N two) (N*two) (two*N))
      (identityMat (two*N)) (two*N) (two*N) := by
  refine matEq_trans ?_ (shuffle_gram hn Common.one_le_two)
  exact matMul_congr_left _ _ _ _ (matMul_congr_right _ _ _ _ (matKron_id N two))

theorem single_of_gaussian (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let w := args q p d f
    (Γ ⊢[PRAAx] matEq (matMul (shuffle N two) B (N*two) (two*N) (s*two))
      (realified W N s) (N*two) (s*two)) →
    (Γ ⊢[PRAAx] gaussianBound W N s v b w) →
    (Γ ⊢[PRAAx] singleBound (action (permutation true)) (identityMat (two*N))
      (doubleMetric (identityMat s) s) B N (two*N) (s*two) v b (data two N w)) := by
  intro N w eq bound
  have hn := total_pos d f hq hp
  have gs := sym (Γ := Γ) N
  have gp := pivots (Γ := Γ) N
  have it := sym (Γ := Γ) two
  have ip := pivots (Γ := Γ) two
  have ambient := singleBound_of_rankBound gs gp hn bound
  exact singleBound_of_embedding (symmetric_matKron _ _ _ _ gs it)
    (positivePivots_matKron _ _ _ _ gs gp it ip) (sym _) (pivots _)
    (symmetric_matKron _ _ _ _ (sym s) it) (positivePivots_matKron _ _ _ _ (sym s) (pivots s) it ip)
    (double_gram hn) eq (interleave_regular d f hq hp Common.one_le_two) ambient

#print axioms double_gram
#print axioms single_of_gaussian

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

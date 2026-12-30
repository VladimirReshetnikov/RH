import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGreedyGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyFullRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyIndependentBasis

/-! # Measuring greedy columns in a second metric

Select the columns using G and then apply a rectangular map R.
A left inverse on the range of the projector suffices for full
rank. The length tests for the new metric concern the translates
before selection, and the determinant uses only the accepted rank. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalDivision (positive)
open RationalFullRankSolver (fullColumns full_of_recovery gram_of_rank)
open RationalGreedySubspaceSelection (greedyBasis greedyRank greedy199Param translateBlockBody)
open RationalLoewnerAndFischer (positive_determinant_of_positivePivots)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric matTrace)
open RationalMetricTraceInequalities (orthProjector)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P R D B m L r : PTm n}

theorem full_on_range (rank : Γ ⊢[PRAAx] fullColumns B m r)
    (fix : Γ ⊢[PRAAx] matEq (matMul P B m m r) B m r)
    (back : Γ ⊢[PRAAx] matEq (matMul D (matMul R P L m m) m L m) P m m) :
    Γ ⊢[PRAAx] fullColumns (matMul R B L m r) L r := by
  refine full_of_recovery (A := D) rank ?_
  exact ipra_chain matEq_trans [matEq_symm fix, matMul_congr_left B m m r (matEq_symm back),
    matMul_assoc D (matMul R P L m m) B m L m r,
    matMul_congr_right D m L r (matMul_assoc R P B L m m r),
    matMul_congr_right D m L r (matMul_congr_right R L m r fix)]

theorem projected_greedy_rank {U : PTm 2} {G X N k v y : PTm n} (j : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m)
    (tr : Γ ⊢[PRAAx] matTrace P m ≐ natCode v)
    (hn : Γ ⊢[PRAAx] le one N) (sub : Γ ⊢[PRAAx] inside U P X N m k y)
    (back : Γ ⊢[PRAAx] matEq (matMul D (matMul R P L m m) m L m) P m m) :
    let z := greedy199Param G zero X m k y
    let t := greedyRank (translateBlockBody U) G N m k z j
    let A := greedyBasis (translateBlockBody U) G N m k z j
    Γ ⊢[PRAAx] fullColumns (matMul R A L m t) L t := by
  intro z t A
  have h := translated_basis_with U G zero P X N m k v y j sg pg pr tr hn sub
  exact full_on_range (greedy_full (translateBlockBody U) G N m k z j sg pg) h.andE₂.andE₂ back

theorem readout_gram_of_cap {J a : PTm n} (sj : Γ ⊢[PRAAx] symmetric J L)
    (pj : Γ ⊢[PRAAx] positivePivots J L)
    (rank : Γ ⊢[PRAAx] fullColumns B L r) (cap : Γ ⊢[PRAAx] columnCap J B L r a) :
    let g := determinant (metricGram J B L r) r
    Γ ⊢[PRAAx] positive g ⋏ rationalLE g (power a r) := by
  intro g
  have piv := gram_of_rank _ _ _ _ sj pj rank
  exact .andI (positive_determinant_of_positivePivots _ _ (metricGram_symmetric _ _ _ _ sj) piv)
    (gram_of_cap sj piv cap)

#print axioms full_on_range
#print axioms projected_greedy_rank
#print axioms readout_gram_of_cap

end LeanProofs.IPRA.Analysis.RationalIndependentColumns

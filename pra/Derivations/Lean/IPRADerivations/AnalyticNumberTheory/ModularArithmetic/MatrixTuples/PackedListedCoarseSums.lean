import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignatureGrouping
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartIntegral

/-! # Coarse integrals as sums over the retained signature indices

Move the unit and signature test outside each weighted term.
The coarse residue selector can then be applied to the original
weight before grouping. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply select subst_select select_zero select_one)
open RationalDivision (multiply_zero_right rationalEq_of_eq)
open RationalFiniteSum (sum sum_ext termwiseEq term maskedSum maskedTerms_at)
open RationalGaussianEmbedding (scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem listedValue.multiply (G : PTm 2) (p a m h L z X c D : PTm n) :
    Γ ⊢[PRAAx] RationalArithmetic.multiply c (listedValue G p a m h L z X D) ≐
      select (listedBit G p a m h L z X) scalarZero (RationalArithmetic.multiply c D) := by
  ipra_rw [listedValue_eq_select] using [subst_multiply]
  ipra_cases (listedBit_cases G p a m h L z X) as [off,on]
  · exact ipra_chain [multiply_congr (.eqRefl _) (select_zero _ _ _ off),
      multiply_zero_right c,← select_zero _ _ _ off]
  exact (multiply_congr (.eqRefl _) (select_one _ _ _ on)).eqTrans (select_one _ _ _ on).eqSymm

theorem coarseIntegral.listed (G W : PTm 2) (p a m h L u R x w N X : PTm n) :
    let z := readingContext p a m h u R x
    let y := listedLiftArgs p a m h
    Γ ⊢[PRAAx] coarseIntegral deepLifts (listedWeights G W) p m N y (listedArgs L z w) X ≐
      maskedSum (coarseTerms deepLifts W) (signatureMask G deepLifts) N
        (coarseArgs p m y w X) (filterArgs p a m h L z y) := by
  refine sum_ext _ _ _ _ _ ?_
  unfold termwiseEq term
  ipra_enter [_hi] using [RationalArgmin.subst_rationalEq,subst_inst2,subst_coarseArgs,subst_filterArgs,
    subst_pairT,subst_listedLiftArgs,subst_readingContext,subst_listedArgs]
  apply rationalEq_of_eq
  ipra_rw [maskedTerms_at,signatureMask_at,coarseTerms_at,coarseTerms_at,listedWeights_at]
    using [subst_multiply,subst_select]
  exact listedValue.multiply _ _ _ _ _ _ _ _ _ _

theorem coarseIntegral.grouped (G W : PTm 2) (p a m h L u R x w N X : PTm n) :
    let z := readingContext p a m h u R x
    let y := listedLiftArgs p a m h
    Γ ⊢[PRAAx] coarseIntegral deepLifts (listedWeights G W) p m N y (listedArgs L z w) X ≐
      sum (signatureSums G deepLifts (coarseTerms deepLifts W)) L
        (pairT N (pairT (filterArgs p a m h L z y) (coarseArgs p m y w X))) :=
  (coarseIntegral.listed G W p a m h L u R x w N X).eqTrans
    (signatureSums.total _ _ _ _ _ _ _ _ _ _ _ _).eqSymm

#print axioms listedValue.multiply
#print axioms coarseIntegral.listed
#print axioms coarseIntegral.grouped

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

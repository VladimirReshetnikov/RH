import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeyMasks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBitProduct

/-! # Writing the two masses as masked sums of the same weights

Combine the listed test with each cell indicator. Equality of
rational values suffices for the summands, since the finite sum
returns a canonical code. -/

set_option autoImplicit false
set_option maxHeartbeats 1640000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (select subst_select subst_multiply)
open RationalFiberSum (maskWeights maskWeights_at masked_product)
open RationalFiniteSum (sum sum_ext termwiseEq term)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra (isEq_cases subst_isEq)
open RationalSignedInteger (subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem listedWeights_select (G W : PTm 2) (p a m h L u R x w i : PTm n) :
    let v := readingContext p a m h u R x
    Γ ⊢[PRAAx] inst2 (listedWeights G W) i (listedArgs L v w) ≐
      select (listedBit G p a m h L v (keyMatrix p a m h i)) scalarZero (inst2 W i w) := by
  have e := listedWeights_at (Γ := Γ) G W p a m h u R x L w i
  dsimp only at e
  ipra_rw [deepLifts_at_signature] at e using [subst_listedValue]
  exact e.eqTrans (listedValue_eq_select G _ _ _ _ _ _ _ _)

theorem standardMass.masked (G W : PTm 2) (p a m h z j L u R x w N : PTm n) :
    let v := readingContext p a m h u R x
    Γ ⊢[PRAAx] standardMass deepLifts (listedWeights G W) p a m N (listedLiftArgs p a m h)
      (listedArgs L v w) j ≐ sum (maskWeights (sourceMask G) (rawWeight W)) N (keyArgs p a m h z j L v w) := by
  dsimp only
  unfold standardMass
  refine sum_ext _ _ _ _ _ ?_
  unfold termwiseEq term
  ipra_enter [_hi] using [subst_rationalEq,subst_inst2,subst_pairT,subst_standardArgs,subst_listedLiftArgs,
    subst_listedArgs,subst_readingContext,subst_keyArgs]
  rw [maskWeights_at]
  ipra_rw [standardTerms_at,deepLifts_at_signature,listedWeights_select,sourceMask_at,rawWeight_at] using
    [subst_rationalEq,subst_multiply,subst_natCode,subst_isEq,subst_localPack,subst_select]
  exact masked_product _ _ (isEq_cases _ _)

theorem cellMass.masked (G W : PTm 2) (p a m h z j L u R x w N : PTm n) :
    let v := readingContext p a m h u R x
    Γ ⊢[PRAAx] cellMass deepLifts (listedWeights G W) p a m z N (listedLiftArgs p a m h)
      (listedArgs L v w) j ≐ sum (maskWeights (targetMask G) (rawWeight W)) N (keyArgs p a m h z j L v w) := by
  dsimp only
  refine (cellMass_selectedTerms _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine sum_ext _ _ _ _ _ ?_
  unfold termwiseEq term
  ipra_enter [_hi] using [subst_rationalEq,subst_inst2,subst_pairT,subst_sampleArgs,subst_listedLiftArgs,
    subst_listedArgs,subst_readingContext,subst_keyArgs]
  rw [maskWeights_at]
  ipra_rw [selectedTerms_at,deepLifts_at_signature,listedWeights_select,targetMask_at,rawWeight_at] using
    [subst_rationalEq,subst_multiply,subst_natCode,subst_cellSelection,subst_select]
  exact masked_product _ _ (cellSelection_cases _ _ _ _ _ _)

#print axioms listedWeights_select
#print axioms standardMass.masked
#print axioms cellMass.masked

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

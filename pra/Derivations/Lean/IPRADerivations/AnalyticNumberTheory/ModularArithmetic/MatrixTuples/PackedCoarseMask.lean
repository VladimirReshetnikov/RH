import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMaskedMass
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartIntegral

/-! # The filtered coarse integral as a masked sum

Use the same key arguments and raw weights as the two cell masses.
The coarse mask ignores the frame and the weight parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1640000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BooleanBits (Bit band band_bit)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (subst_select subst_multiply)
open RationalFiberSum (maskWeights maskWeights_at masked_product)
open RationalFiniteSum (sum sum_ext termwiseEq term)
open RationalMatrixAlgebra (isEq isEq_cases subst_isEq)
open RationalSignedInteger (subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coarseMask (G : PTm 2) : PTm 2 :=
  let left := fstT (var 1)
  let right := sndT (var 1)
  let p := fstT (fstT left)
  let a := sndT (fstT left)
  let m := fstT (sndT left)
  let h := sndT (sndT left)
  let j := sndT (fstT right)
  let L := fstT (fstT (sndT right))
  let v := sndT (fstT (sndT right))
  let X := keyMatrix p a m h (var 0)
  band (isEq (localPack p one m m X) j) (listedBit G p a m h L v X)

theorem coarseMask_at (G : PTm 2) (p a m h z j L v w i : PTm n) :
    let X := keyMatrix p a m h i
    Γ ⊢[PRAAx] inst2 (coarseMask G) i (keyArgs p a m h z j L v w) ≐
      band (isEq (localPack p one m m X) j) (listedBit G p a m h L v X) := by
  dsimp only
  ipra_eval! [coarseMask,keyArgs,listedArgs,band,subst_isEq,subst_localPack,
    subst_listedBit,subst_keyMatrix]

theorem coarseMask_cases (G : PTm 2) (p a m h z j L v w i : PTm n) :
    Γ ⊢[PRAAx] Bit (inst2 (coarseMask G) i (keyArgs p a m h z j L v w)) := by
  unfold Bit
  ipra_rw [coarseMask_at]
  exact band_bit (isEq_cases _ _) (listedBit_cases G _ _ _ _ _ _ _)

theorem coarseMask_independent (G : PTm 2) (p a m h z j L v w w' i : PTm n) :
    Γ ⊢[PRAAx] inst2 (coarseMask G) i (keyArgs p a m h z j L v w) ≐
      inst2 (coarseMask G) i (keyArgs p a m h z j L v w') :=
  (coarseMask_at G p a m h z j L v w i).eqTrans (coarseMask_at G p a m h z j L v w' i).eqSymm

theorem coarseIntegral.masked (G W : PTm 2) (p a m h z j L u R x w N : PTm n) :
    let v := readingContext p a m h u R x
    Γ ⊢[PRAAx] coarseIntegral deepLifts (listedWeights G W) p m N (listedLiftArgs p a m h)
      (listedArgs L v w) j ≐ sum (maskWeights (coarseMask G) (rawWeight W)) N
        (keyArgs p a m h z j L v w) := by
  dsimp only
  unfold coarseIntegral
  refine sum_ext _ _ _ _ _ ?_
  unfold termwiseEq term
  ipra_enter [_hi] using [subst_rationalEq,subst_inst2,subst_pairT,subst_coarseArgs,subst_listedLiftArgs,
    subst_listedArgs,subst_readingContext,subst_keyArgs]
  rw [maskWeights_at]
  ipra_rw [coarseTerms_at,deepLifts_at_signature,listedWeights_select,coarseMask_at,rawWeight_at] using
    [subst_rationalEq,subst_multiply,subst_natCode,subst_isEq,subst_localPack,subst_select]
  exact masked_product _ _ (isEq_cases _ _)

#print axioms coarseMask_at
#print axioms coarseMask_cases
#print axioms coarseMask_independent
#print axioms coarseIntegral.masked

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

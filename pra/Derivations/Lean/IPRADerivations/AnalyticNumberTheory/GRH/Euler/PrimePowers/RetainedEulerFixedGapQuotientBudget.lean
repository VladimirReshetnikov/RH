import IPRADerivations.Analysis.Exponential.Names.Derivatives.GaussianNamedExponentialTaylorTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerLogarithmicDerivative

/-! Bound the retained quotient sampling charge by a polynomial in the
physical denominator whose coefficients depend only on the positive gap. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerFixedGapQuotientBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianNameArithmetic (multiplyModulus)
open GaussianNameReciprocal (R modulus)
open GaussianRationalHorner (positive_product)
open GaussianRationalReciprocal (bound_congr)
open GaussianRootSchedule (binaryLength binary_length_minimal)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open RawCharacterFractionalLogName (source nameF data)
open RawCharacterFractionalLogTail (strideBudget)
open RetainedEulerLogarithmicDerivative (costAtGap)
open RetainedFractionalNameInverse (witness reciprocal_input)
open RetainedMobiusRightStripLower (denominatorLinear)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem dyadic_inverse_radius (A : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le (R (binaryLength A)) (num 4*A) := by
  let w := binaryLength A
  refine .orE (lt_or_le zero w) ?_ ?_
  · let Δ := lt zero w :: Γ
    have hw : Δ ⊢[PRAAx] le one w := .hyp0
    have hPred : Δ ⊢[PRAAx] lt (pred w) w := Common.pred_lt (Common.pos_of_one_le hw)
    have pay : Δ ⊢[PRAAx] le (unit (pred w)) A := by
      refine .orE (lt_or_le (unit (pred w)) A) (le_of_lt .hyp0) ?_
      exact .botE _ ((binary_length_minimal A (pred w) hPred).wk.impE .hyp0)
    have read : Δ ⊢[PRAAx] R w ≐ num 4*unit (pred w) :=
      (pw_succ two w).eqTrans
        ((congrMul ((congrAp2 powF (Common.pos_of_one_le hw) (.eqRefl two)).eqTrans
          (pw_succ two (pred w))) (.eqRefl two)).eqTrans (by
            change Δ ⊢[PRAAx] pw two (pred w)*two*two ≐ num 4*pw two (pred w)
            ipra_ring))
    exact le_congr read.eqSymm (.eqRefl _) (mul_le_mul_left (num 4) pay)
  · have hZero : le w zero :: Γ ⊢[PRAAx] w ≐ zero := le_antisymm .hyp0 (zero_le w)
    have read : le w zero :: Γ ⊢[PRAAx] R w ≐ two :=
      (congrAp2 powF (congrSucc hZero) (.eqRefl two)).eqTrans (pw_numeral 2 1)
    have hFour : le w zero :: Γ ⊢[PRAAx] le two (num 4) :=
      le_of_eq_add (d := two) (by ipra_ring)
    exact le_congr read.eqSymm (.eqRefl _)
      (le_trans hFour (le_congr (Common.mul_one_right _) (.eqRefl _)
        (mul_le_mul_left (num 4) hA.wk)))

/-- A positive budget has a dyadic majorant at most four times as large. -/
theorem binary_unit_le (A : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le (unit (binaryLength A)) (num 4*A) :=
  le_trans (unit_monotone (le_succ_self _)) (dyadic_inverse_radius A hA)

private theorem reciprocal_initial_bound (q o a b u v den : PTm n)
    (h : Γ ⊢[PRAAx] source q o a b den) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded
      (ap2 (GaussianNameReciprocal.nameF nameF) zero
        (GaussianNameReciprocal.nameData (witness b) (data q o a b u v den zero)))
      (R (witness b)) one := by
  let x := data q o a b u v den zero
  let w := witness b
  let s := GaussianFastValueCut.exponent (modulus w) zero
  let z := GaussianNameReciprocal.raw nameF w x s
  have inv := reciprocal_input q o a b u v den h
  have bound := GaussianNameReciprocal.raw_bound nameF w x s inv.andE₁ inv.andE₂
  exact bound_congr (GaussianNameReciprocal.name_at nameF w x zero).eqSymm
    (.eqRefl _) (.eqRefl _)
    ((GaussianFastValueCut.recode_bound_iff z (R w) one (le_refl _)).iffMpr bound)

/-- A majorant independent of character and complex phase data. -/
def costCap (b gapDen : PTm n) :=
  let B := two*denominatorLinear b
  let W := num 4*B
  let L := two*strideBudget one gapDen
  L*(B*W*two+(W*W+one))+((two*L+two)+(two*W+two)+one)

ipra_subst costCap [RetainedMobiusRightStripLower.denominatorLinear,GaussianDyadicPrefixBounds.subst_capLinear,
  RawCharacterFractionalLogTail.subst_strideBudget,PTm.subst_num,one,two]

/-- The exact quotient error is paid by the fixed-gap polynomial cap. -/
theorem cost_le_cap (q o a b gapDen u v den : PTm n)
    (h : Γ ⊢[PRAAx] source q o a b den)
    (hGapDen : Γ ⊢[PRAAx] le one gapDen)
    (hGap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap gapDen a b) :
    Γ ⊢[PRAAx] le (costAtGap q o a b gapDen u v den) (costCap b gapDen) := by
  let B := two*denominatorLinear b
  let W := num 4*B
  let L := two*strideBudget one gapDen
  let w := witness b
  let f := GaussianNameReciprocal.nameF nameF
  let x := data q o a b u v den one
  let z := GaussianNameReciprocal.nameData w (data q o a b u v den zero)
  have hB := positive_product (Γ := Γ) two (denominatorLinear b) Common.one_le_two
    (RetainedFractionalNameInverse.denominator_positive b)
  have hw : Γ ⊢[PRAAx] le (R w) W := dyadic_inverse_radius B hB
  have hmod : Γ ⊢[PRAAx] le (modulus w) (W*W) := le_mul_mono hw hw
  have invPart := add_le_add₂ (mul_le_mul_right two (mul_le_mul_left B hw)) (add_le_add_right one hmod)
  have hLog := RetainedVaryingEulerNamedReadback.logarithmic_name_bound_at_gap
    zero q o a b gapDen u v den h hGapDen hGap
  have hInv := reciprocal_initial_bound q o a b u v den h
  have logRadius : Γ ⊢[PRAAx] le (GaussianNameBounds.U nameF x) (two*L+two) :=
    GaussianNamedExponentialTaylorTransport.radius_from_sample _ _ _ hLog
  have invRadius : Γ ⊢[PRAAx] le (GaussianNameBounds.U f z) (two*W+two) :=
    le_trans (GaussianNamedExponentialTaylorTransport.radius_from_sample _ _ _ hInv)
      (add_le_add_right two (mul_le_mul_left two hw))
  have mulPart : Γ ⊢[PRAAx] le (multiplyModulus nameF f x z+one) ((two*L+two)+(two*W+two)+one) :=
    add_le_add_right one (add_le_add₂ logRadius invRadius)
  exact add_le_add₂ (mul_le_mul_left L invPart) mulPart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerFixedGapQuotientBudget

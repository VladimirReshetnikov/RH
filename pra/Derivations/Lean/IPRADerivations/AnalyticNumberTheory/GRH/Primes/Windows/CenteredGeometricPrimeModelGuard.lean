import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeModel
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.EulerProduct
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue

/-! The original grid assumptions pay the exact normalization and the
additional cofinal physical scale of the centered model. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeModelGuard

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (phi_one)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (gcd_one_left)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (inst2_tot phi totBody)
open CenteredGeometricPrimeModel (amplitudeScale normalizedModel original_model_normalized sourceDenominator)
open CenteredGeometricPrimeMoment (Data common momentScale)
open CenteredGeometricPrimeSource (sourceNeg sourcePos)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open PrimeRemainderGeometricHinge (lastCutoff primeHinge)
open SignedGammaGeometricAmplitudeBound (weightDenominator)
open SignedGammaGeometricRowPayment (modelValue)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original integer totient is positive for every admissible
positive modulus, including the single-residue case. -/
theorem totient_positive (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) : Γ ⊢[PRAAx] le one (phi q) := by
  refine .orE (lt_or_eq_of_le hq) ?_ ?_
  · have counted : lt one q :: Γ ⊢[PRAAx] inst2 totBody one q ≐ one := by
      rw [inst2_tot]
      exact eqb_of_eq (gcd_one_left q)
    exact le_congr counted (.eqRefl _) (term_le_sum totBody (x := q) Prf.hyp0)
  · have atModulus : (one ≐ q) :: Γ ⊢[PRAAx] phi one ≐ phi q :=
      congrAp2 (sumF totBody) Prf.hyp0 Prf.hyp0
    exact le_congr (.eqRefl one) (phi_one.eqSymm.eqTrans atModulus) (le_refl one)

/-- The cutoff factorial and positive growth base are positive in the
actual centered source denominator. -/
theorem common_positive (data : Data) (x : PTm n) : Γ ⊢[PRAAx] le one (common data x) := by
  let J := fact (scalarAt (lastCutoff data.grid data.horizon) x)
  let N := scalarAt data.horizon x
  let A := scalarAt (primeHinge data.grid data.horizon zero).largeBase x
  have hA : Γ ⊢[PRAAx] le one A := by
    simp only [A,primeHinge,scalarAt,PTm.subst_succ,PTm.subst_num,subst_ap2]
    exact pw_one_le (Common.one_le_succ _) _
  exact positive_product J (pw A N) (factorial_positive _) (pw_one_le hA N)

/-- The literal centering amplitude and all three finite denominator
factors are positive on the original geometric grid. -/
theorem model_denominators_positive (data : Data) (x : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x)) :
    Γ ⊢[PRAAx] le one (amplitudeScale data x) ⋏ le one (common data x) ⋏
      le one (phi (scalarAt data.arithmetic.modulus x)) ⋏ le one (sourceDenominator data x) := by
  let S := scalarAt data.grid.denominator x
  let N := scalarAt data.horizon x
  let K := scalarAt data.grid.order x
  let F := fact (scalarAt data.arithmetic.horizon x)
  have hAmp : Γ ⊢[PRAAx] le one (amplitudeScale data x) := positive_product _ _
    (positive_product _ _ (pw_one_le ha K) (pw_one_le hS K))
    (positive_product (num 9) _ (Common.one_le_succ (num 8)) (pw_one_le (Common.one_le_succ S) N))
  have hB := common_positive (Γ := Γ) data x
  have hPhi := totient_positive (scalarAt data.arithmetic.modulus x) hq
  have hD : Γ ⊢[PRAAx] le one (sourceDenominator data x) :=
    positive_product _ F (positive_product _ _ hB hPhi) (factorial_positive _)
  exact .andI hAmp (.andI hB (.andI hPhi hD))

/-- The cofinal scale which multiplies the normalized signed model. -/
def physicalScale (data : Data) (x : PTm n) : PTm n :=
  radiusPoint (pw (scalarAt data.grid.scale x) (num 3)) (succ (scalarAt data.grid.denominator x))

/-- The original grid amplitude, cutoff scale, totient, and harmonic
factorial, together with the cofinal scale denominator. -/
def scaledDenominator (data : Data) (x : PTm n) : PTm n :=
  succ (scalarAt data.grid.denominator x)*(amplitudeScale data x*sourceDenominator data x)

/-- The exact multiplier applied to the literal signed model row. -/
def scaledNormalizer (data : Data) (x : PTm n) : PTm n :=
  radiusPoint (pw (scalarAt data.grid.scale x) (num 3)) (scaledDenominator data x)

theorem scaled_denominator_positive (data : Data) (x : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x)) :
    Γ ⊢[PRAAx] le one (scaledDenominator data x) := by
  have guard := model_denominators_positive data x ha hS hq
  exact positive_product _ _ (Common.one_le_succ _) (positive_product _ _ guard.andE₁ guard.andE₂.andE₂.andE₂)

/-- Retain the true rational scale for a fractional sample error. -/
theorem scaled_normalizer_fractional_bound (data : Data) (x : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x)) :
    Γ ⊢[PRAAx] bounded (scaledNormalizer data x) (pw (scalarAt data.grid.scale x) (num 3)) (scaledDenominator data x) :=
  radius_bounded _ _ (scaled_denominator_positive data x ha hS hq)

private theorem le_product_right (u v : PTm n) (hv : Γ ⊢[PRAAx] le one v) : Γ ⊢[PRAAx] le u (u*v) :=
  le_congr (Common.mul_one_right u) (.eqRefl _) (mul_le_mul_left u hv)

private theorem unit_radius_of_le (u v : PTm n) (hv : Γ ⊢[PRAAx] le one v) (huv : Γ ⊢[PRAAx] le u v) :
    Γ ⊢[PRAAx] bounded (radiusPoint u v) one one :=
  bounded_radius_mono _ _ _ _ _ hv (le_refl one)
    (le_congr (Common.mul_one_right u).eqSymm (one_mul v).eqSymm huv) (radius_bounded u v hv)

/-- The original coarse grid floor can pay the outer scale by itself. -/
theorem physical_scale_unit (data : Data) (x : PTm n)
    (hfloor : Γ ⊢[PRAAx] le (pw (scalarAt data.grid.scale x) (num 3)) (succ (scalarAt data.grid.denominator x))) :
    Γ ⊢[PRAAx] bounded (physicalScale data x) one one :=
  unit_radius_of_le _ _ (Common.one_le_succ _) hfloor

/-- The complete model scale is in the unit disk if the coarse floor
already pays the outer scale. -/
theorem scaled_normalizer_unit_of_grid (data : Data) (x : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hfloor : Γ ⊢[PRAAx] le (pw (scalarAt data.grid.scale x) (num 3)) (succ (scalarAt data.grid.denominator x))) :
    Γ ⊢[PRAAx] bounded (scaledNormalizer data x) one one := by
  have guard := model_denominators_positive data x ha hS hq
  exact unit_radius_of_le _ _ (scaled_denominator_positive data x ha hS hq) (le_trans hfloor
    (le_product_right _ _ (positive_product _ _ guard.andE₁ guard.andE₂.andE₂.andE₂)))

/-- The original moment order can instead pay the cubic numerator from
inside the amplitude. -/
theorem scaled_normalizer_unit_of_order (data : Data) (x : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hK : Γ ⊢[PRAAx] le (num 3) (scalarAt data.grid.order x)) :
    Γ ⊢[PRAAx] bounded (scaledNormalizer data x) one one := by
  let a := scalarAt data.grid.scale x
  let S := scalarAt data.grid.denominator x
  let K := scalarAt data.grid.order x
  let N := scalarAt data.horizon x
  have guard := model_denominators_positive data x ha hS hq
  have hW : Γ ⊢[PRAAx] le one (weightDenominator S N) :=
    positive_product (num 9) _ (Common.one_le_succ (num 8)) (pw_one_le (Common.one_le_succ S) N)
  have hP : Γ ⊢[PRAAx] le (pw a (num 3)) (momentScale data x) :=
    le_trans (pw_le_pw_exp ha hK) (le_product_right (pw a K) (pw S K) (pw_one_le hS K))
  have hA : Γ ⊢[PRAAx] le (pw a (num 3)) (amplitudeScale data x) :=
    le_trans hP (le_product_right (momentScale data x) (weightDenominator S N) hW)
  let D := amplitudeScale data x*sourceDenominator data x
  have hAD : Γ ⊢[PRAAx] le (amplitudeScale data x) D := le_product_right _ _ guard.andE₂.andE₂.andE₂
  have hDS : Γ ⊢[PRAAx] le D (scaledDenominator data x) :=
    le_congr (one_mul D) (.eqRefl _) (mul_le_mul_right D (Common.one_le_succ S))
  exact unit_radius_of_le _ _ (scaled_denominator_positive data x ha hS hq) (le_trans hA (le_trans hAD hDS))

/-- Multiplying the literal signed model by its exact normalization
and cofinal scale is the same as scaling the normalized prime and charges. -/
theorem model_at_physical_scale (data : Data) (x z : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x)) :
    Γ ⊢[PRAAx] qmul (scaledNormalizer data x)
      (modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) x z) ≐
      qmul (physicalScale data x) (normalizedModel data x z) := by
  let A := amplitudeScale data x
  let D := sourceDenominator data x
  let B := succ (scalarAt data.grid.denominator x)
  let P := pw (scalarAt data.grid.scale x) (num 3)
  let m := modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) x z
  have guard := model_denominators_positive data x ha hS hq
  have hD : Γ ⊢[PRAAx] le one (A*D) := positive_product _ _ guard.andE₁ guard.andE₂.andE₂.andE₂
  have scale : Γ ⊢[PRAAx] qmul (physicalScale data x) (radiusPoint one (A*D)) ≐ scaledNormalizer data x :=
    (radius_multiply P B one (A*D) (Common.one_le_succ _) hD).eqTrans
      (radius_congr (Common.mul_one_right P) (.eqRefl _))
  have normalized := original_model_normalized data x z guard.andE₁ guard.andE₂.andE₁ guard.andE₂.andE₂.andE₁
  exact (qmul_congr scale.eqSymm (.eqRefl m)).eqTrans
    ((qmul_associative _ _ m).eqTrans (qmul_congr (.eqRefl _) normalized))

/-- Preserve the precise fraction in a sample error when transporting
from the raw model to its physical normalization. -/
theorem model_physical_scale_error (data : Data) (x z y E H : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hH : Γ ⊢[PRAAx] le one H)
    (near : Γ ⊢[PRAAx] distanceBounded (modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) x z) y E H) :
    Γ ⊢[PRAAx] distanceBounded (qmul (physicalScale data x) (normalizedModel data x z))
      (qmul (scaledNormalizer data x) y) (pw (scalarAt data.grid.scale x) (num 3)*E) (scaledDenominator data x*H) :=
  distance_congr (model_at_physical_scale data x z ha hS hq) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left (scaled_denominator_positive data x ha hS hq) hH
      (scaled_normalizer_fractional_bound data x ha hS hq) near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeModelGuard

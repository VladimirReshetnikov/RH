import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierLowCell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightNamedKernel

/-! The parity-one Gamma kernel cancels the possible inverse-square-root
growth of the original Mellin power on the low-time half of the mesh. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaLowTimeNorm

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerIntegrandName (powerF powerData power_regular)
open GaussianEuclideanDistanceName (fraction fraction_order fraction_represents)
open GaussianExponentialRealPart (squarePrecision)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_congr distance_two_errors norm_from_distance_same)
open GaussianRationalHorner (qmul ofGaussian_canonical positive_product)
open GaussianRationalL1 (nonnegative_of_representation)
open GaussianRationalMetric (bounded distanceBounded qnormSq squaredTolerance)
open GaussianRationalPowerAlgebra (power_one qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalSyntheticBounds (natCode natCode_add add_monotone)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply_monotone)
open RationalNonnegativePowers (fraction_multiply)
open TwistThetaGaussianParityVariation (sample)
open TwistThetaGaussianVariation (unit_sample)
open TwistThetaRightNamedKernel (namedCell)
open TwistThetaRightPhase (rawPhase)
open TwistThetaStripMollifierLowCell (cell_squared_bound)
open TwistThetaStripMollifierLowPower (original_squared_upper)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem parity_one_time_cap (a V z r : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] bounded (sample a V one z r) a V := by
  have read := power_one (radiusPoint a V) (ofGaussian_canonical _ _ hV)
  exact bound_congr (qmul_congr read (.eqRefl _)).eqSymm (Common.mul_one_right a) (Common.mul_one_right V)
    (bounded_product _ _ a V one one hV (le_refl one) (radius_bounded a V hV) (unit_sample a V z r hV).andE₂)

/-- At an arbitrary original observation clock, the parity-one weight
pays the low-time Mellin growth before the mesh width is applied. -/
theorem low_kernel_norm (a V z r p w R B : PTm n)
    (source : Γ ⊢[PRAAx] GaussianEulerLowerPowerOrder.source w R B two a V) :
    Γ ⊢[PRAAx] bounded (qmul (rawPhase p w B a V) (sample a V one z r)) (num 4) one := by
  let x := powerData w B a V
  let q := squarePrecision powerF p x
  let u := ap2 powerF q x
  let v := sample a V one z r
  unfold GaussianEulerLowerPowerOrder.source GaussianPositiveRationalLogarithm.source at source
  ipra_rcases source as ⟨hZ, ⟨ha, hV⟩, below⟩
  have original : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source w B a V :=
    .andI hZ.andE₂.andE₁.andE₁ (.andI ha hV)
  have unitV := parity_one_time_cap a V z r hV
  have hVV := positive_product V V hV hV
  have hP := unit_positive (Γ := Γ) p
  have squared := cell_squared_bound u v a V a V p hV unitV
    (original_squared_upper p w R B a V (.andI hZ (.andI (.andI ha hV) below)))
  have timeSign := nonnegative_of_representation (fraction V a) V a ha (fraction_represents V a ha)
  have weight := multiply_monotone (fraction V a) (qnormSq v) (fraction (a*a) (V*V)) timeSign unitV
  have weighted : Γ ⊢[PRAAx] rationalLE (weightedNorm v V a) (natCode one) :=
    transitive (rationalLE_congr (.eqRefl _) (fraction_multiply V a (a*a) (V*V) ha hVV) weight)
      (fraction_order (V*(a*a)) (a*(V*V)) one one (positive_product _ _ ha hVV) (le_refl one)
        (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (a*V) below)))
  have error : Γ ⊢[PRAAx] rationalLE (fraction (a*a) ((V*V)*unit p)) (natCode one) :=
    fraction_order _ _ _ _ (positive_product _ _ hVV hP) (le_refl one)
      (le_congr (one_mul _).eqSymm (one_mul _).eqSymm
        (le_trans (sq_le_sq below) (le_congr (Common.mul_one_right _) (.eqRefl _)
          (mul_le_mul_left (V*V) hP))))
  have total := transitive squared (rationalLE_congr (.eqRefl _) (natCode_add one one)
    (add_monotone _ _ _ _ weighted error))
  have paid : Γ ⊢[PRAAx] rationalLE (natCode (one+one)) (squaredTolerance two one) :=
    fraction_order (one+one) one (two*two) (one*one) (le_refl one) (positive_product _ _ (le_refl one) (le_refl one))
      (by ipra_le!)
  have regular := GaussianNameEquivalence.point_at powerF x p q (power_regular w B a V original)
  have changePhase := distance_two_errors _ _ (unit p) (unit q) one hP (unit_positive q) (le_refl one) hP
    (unit_positive q) regular
  have vBound : Γ ⊢[PRAAx] bounded v one one :=
    (TwistThetaRightGaussianBounds.sample_bounds a V one z r ha hV (le_refl one)).andE₁
  let raw := rawPhase p w B a V
  have changeCell := multiply_distance_bound v raw u two one (le_refl one) vBound changePhase
  have difference : Γ ⊢[PRAAx] distanceBounded (qmul raw v) (qmul u v) two one :=
    distance_congr (qmul_commutative v raw) (qmul_commutative v u) (.eqRefl two) (.eqRefl one) changeCell
  have head : Γ ⊢[PRAAx] bounded (qmul u v) two one := transitive total paid
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (norm_from_distance_same (le_refl one) difference head)

#print axioms low_kernel_norm

/-- The exact low-time row costs at most four mesh widths. -/
theorem low_gamma_cell_norm (i V p z r w R B : PTm n)
    (hR : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two)
    (hV : Γ ⊢[PRAAx] le one V) (small : Γ ⊢[PRAAx] le (succ i) V) :
    Γ ⊢[PRAAx] bounded (namedCell i zero V one p z r w B) (num 4) V := by
  let a := succ i
  let m := radiusPoint one V
  let u := rawPhase r (shifted w B) B a V
  let v := sample (one*a) V one z p
  have source : Γ ⊢[PRAAx] GaussianEulerLowerPowerOrder.source (shifted w B) R B two a V :=
    .andI hR (.andI (.andI (Common.one_le_succ i) hV) small)
  have weight : Γ ⊢[PRAAx] sample a V one z p ≐ v := by
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [(one_mul a).eqSymm, .eqRefl V, .eqRefl one, .eqRefl z, .eqRefl p]
  have cap := bound_congr (qmul_congr (.eqRefl u) weight) (.eqRefl _) (.eqRefl _)
    (low_kernel_norm a V z p r (shifted w B) R B source)
  exact bound_congr (qmul_associative m u v).eqSymm (one_mul (num 4)) (Common.mul_one_right V)
    (bounded_product _ _ one V (num 4) one hV (le_refl one) (radius_bounded one V hV) cap)

#print axioms low_gamma_cell_norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaLowTimeNorm

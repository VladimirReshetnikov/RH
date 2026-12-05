import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalChargeAlignment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalSuffixFactors

/-! The normalized negative prime suffix has the physical factor
`t/(1+t)` at the original positive mesh node. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalNegativeRate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (harmonicSlope)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_den)
open GaussianDominantPairAlgebra
  (radiusPoint radiusNumerator radius_bounded radius_congr radius_multiply radius_numerator_norm radius_power radius_represents)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianNameArithmetic (product_distance sum_distance)
open GaussianNameReciprocal (reciprocal_congr)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric norm_from_distance_same)
open GaussianRationalFiniteGeometric (geometricSum finite)
open GaussianRationalHorner (ofGaussian_canonical positive_product qadd qmul)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalQuotientPerturbation (quotient quotient_distance)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right power qone reciprocal)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianReconstructionRoots (difference_chain)
open PrimeRemainderRationalChargeMass (gap_readback)
open PrimeRemainderRationalRateGap (coarseGap nodeGapCost node_gap_against_physical)
open PrimeRemainderRationalSuffixFactors (gap_covers_common_mass)
open PrimeRemainderZerothPoleComparison (radius_reciprocal)
open SignedGammaExponentialRateStep (multiplier)
open SignedGammaGeometricNormalization (geometric_sum_near_index)
open SignedGammaRationalMeshBase (nodeDenominator nodeNumerator node_gap_budget node_ratio)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unit_radius (P D : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hle : Γ ⊢[PRAAx] le P D) :
    Γ ⊢[PRAAx] bounded (radiusPoint P D) one one :=
  bounded_radius_mono _ _ _ _ _ hD (le_refl one)
    (le_congr (Common.mul_one_right P).eqSymm (one_mul D).eqSymm hle) (radius_bounded P D hD)

private theorem unit_floor (P D : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hle : Γ ⊢[PRAAx] le D P) :
    Γ ⊢[PRAAx] lower (radiusPoint P D) one one :=
  lower_from_representation _ _ D one one hD (le_refl one) (radius_represents P D hD)
    (le_congr (by ipra_ring) ((congrMul (.eqRefl _) (radius_numerator_norm P)).eqTrans (by ipra_ring)).eqSymm
      (Common.mul_le_mul hle hle))

private theorem coarse_gap_radius (S U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] le U V) :
    Γ ⊢[PRAAx] coarseGap S (radiusPoint U V) ≐ radiusPoint (succ S*monus V U) V :=
  (qmul_congr (.eqRefl _) (gap_readback U V hV huv)).eqTrans
    ((radius_multiply (succ S) one (monus V U) V (le_refl one) hV).eqTrans
      (radius_congr (.eqRefl _) (one_mul V)))

private theorem coarse_gap_product (S z g : PTm n) (hz : Γ ⊢[PRAAx] GaussianRationalHorner.canonical z) :
    Γ ⊢[PRAAx] coarseGap S (qmul z g) ≐ qadd (coarseGap S z) (qmul z (coarseGap S g)) := by
  let C := radiusPoint (succ S) one
  let gap := qsub qone g
  have diff : Γ ⊢[PRAAx] qsub z (qmul z g) ≐ qmul z gap :=
    (qsub_congr (qmul_one_right z hz).eqSymm (.eqRefl _)).eqTrans (multiplication_difference z qone g)
  have split : Γ ⊢[PRAAx] qsub qone (qmul z g) ≐ qadd (qsub qone z) (qmul z gap) :=
    (difference_chain qone z (qmul z g)).eqSymm.eqTrans (qadd_congr (.eqRefl _) diff)
  exact (qmul_congr (.eqRefl C) split).eqTrans ((qmul_add _ _ _).eqTrans
    (qadd_congr (.eqRefl _) (GaussianRationalPowerAlgebra.commute_nested C z gap)))

private theorem gap_unit_distance (S z R : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hgap : Γ ⊢[PRAAx] bounded (coarseGap S z) R one) : Γ ⊢[PRAAx] distanceBounded z qone R S := by
  let B := succ S
  let g := qsub qone z
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_succ S
  have shape : Γ ⊢[PRAAx] qmul (radiusPoint one B) (coarseGap S z) ≐ g :=
    qmul_roundtrip (radiusPoint one B) (radiusPoint B one) g (inverse_radius B one hB (le_refl one))
      (qsub_canonical _ _)
  have d : Γ ⊢[PRAAx] distanceBounded qone z R B :=
    bound_congr shape (one_mul R) (.eqRefl B)
      (bounded_product_one_right hB (radius_bounded one B hB) hgap)
  exact distance_radius_mono_den hS (le_succ_self S) (distance_symmetric qone z R B hB d)

/-- The coarse-scaled gap of the original growth base power is its
exponent, with an explicit error at the coarse grid denominator. -/
theorem growth_gap_against_exponent (S A : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] distanceBounded (coarseGap S (radiusPoint (pw S A) (pw (succ S) A)))
      (radiusPoint A one) (A*A) S := by
  let B := succ S
  let v := radiusPoint S B
  let g := power v A
  let C := radiusPoint B one
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_succ S
  have sub : Γ ⊢[PRAAx] qsub qone v ≐ radiusPoint one B :=
    (gap_readback S B hB (le_succ_self S)).eqTrans
      (radius_congr (Common.monus_of_eq (succ_eq_add_one S)) (.eqRefl _))
  have near : Γ ⊢[PRAAx] distanceBounded v qone one B :=
    distance_symmetric qone v one B hB (bound_congr sub.eqSymm (.eqRefl one) (.eqRefl B) (radius_bounded one B hB))
  have sum := geometric_sum_near_index v A one B hB (unit_radius S B hB (le_succ_self S)) near
  have scaled : Γ ⊢[PRAAx] coarseGap S g ≐ geometricSum v A := by
    let w := geometricSum v A
    have inv : Γ ⊢[PRAAx] qmul C (qsub qone v) ≐ qone :=
      (qmul_congr (.eqRefl C) sub).eqTrans (inverse_radius one B (le_refl one) hB)
    have can : Γ ⊢[PRAAx] GaussianRationalHorner.canonical w :=
      GaussianRationalFiniteSum.sum_canonical GaussianRationalFiniteGeometric.body A v
    exact (qmul_congr (.eqRefl C) (finite v A).eqSymm).eqTrans
      ((qmul_associative C (qsub qone v) w).eqSymm.eqTrans
        ((qmul_congr inv (.eqRefl w)).eqTrans (one_mul_canonical w can)))
  have atRatio : Γ ⊢[PRAAx] coarseGap S g ≐ coarseGap S (radiusPoint (pw S A) (pw B A)) :=
    qmul_congr (.eqRefl C) (qsub_congr (.eqRefl qone) (radius_power S B A hB))
  exact distance_radius_mono_den hS (le_succ_self S)
    (distance_congr (scaled.eqSymm.eqTrans atRatio) (.eqRefl _) (congrMul (.eqRefl A) (Common.mul_one_right A)) (.eqRefl B) sum)

private theorem factor_at_coarse_gaps (S U V X Y : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hY : Γ ⊢[PRAAx] le one Y)
    (huv : Γ ⊢[PRAAx] lt U V) (hxy : Γ ⊢[PRAAx] le X Y) :
    let z := radiusPoint U V
    let t := radiusPoint X Y
    Γ ⊢[PRAAx] quotient (coarseGap S z) (coarseGap S (qmul z t)) ≐
      radiusPoint (monus V U*Y) (monus (V*Y) (U*X)) := by
  intro z t
  let B := succ S
  let C := radiusPoint B one
  let G := monus V U
  let H := monus (V*Y) (U*X)
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_succ S
  have hVY : Γ ⊢[PRAAx] le one (V*Y) := positive_product _ _ hV hY
  have hH : Γ ⊢[PRAAx] le one H := le_trans
    (positive_product _ _ (Common.one_le_monus_of_lt U V huv) hY)
    (gap_covers_common_mass U V X Y (le_of_lt huv) hxy)
  have prod := radius_multiply (Γ := Γ) U V X Y hV hY
  have hle : Γ ⊢[PRAAx] le (U*X) (V*Y) := Common.mul_le_mul (le_of_lt huv) hxy
  have denom : Γ ⊢[PRAAx] coarseGap S (qmul z t) ≐ radiusPoint (B*H) (V*Y) :=
    (qmul_congr (.eqRefl C) (qsub_congr (.eqRefl qone) prod)).eqTrans
      (coarse_gap_radius S (U*X) (V*Y) hVY hle)
  have inv := (reciprocal_congr denom).eqTrans (radius_reciprocal (B*H) (V*Y) (positive_product _ _ hB hH) hVY)
  have cancel := radius_rescale (G*Y) H (B*V) hH (positive_product _ _ hB hV)
  exact (qmul_congr (coarse_gap_radius S U V hV (le_of_lt huv)) inv).eqTrans
    ((radius_multiply (B*G) V (V*Y) (B*H) hV (positive_product _ _ hB hH)).eqTrans
      ((radius_congr (by unfold G; ipra_ring) (by unfold H; ipra_ring)).eqTrans cancel))

private theorem summed_rate_quotient (A m Q : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (hm : Γ ⊢[PRAAx] le one (m+A*Q)) :
    Γ ⊢[PRAAx] quotient (radiusPoint m Q) (radiusPoint (m+A*Q) Q) ≐ radiusPoint m (m+A*Q) :=
  (qmul_congr (.eqRefl _) (radius_reciprocal (m+A*Q) Q hm hq)).eqTrans
    ((radius_multiply m Q Q (m+A*Q) hq hm).eqTrans
      ((radius_congr (.eqRefl _) (mul_comm _ _)).eqTrans (radius_rescale m (m+A*Q) Q hm hq)))

/-- The approximation cost for the negative rate from the two coarse
scaled gaps and a bound on the physical numerator divided by Q. -/
def factorCost (A C E F : PTm n) : PTm n := E+C*(E+(F+A*(E+C)))

/-- The exact rate factor uses the same normalized gaps on both sides.
Both denominators are at least one after dividing by the coarse gap. -/
theorem negative_rate_against_physical (S U V X Y A m Q C E F : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hQ : Γ ⊢[PRAAx] le one Q)
    (hV : Γ ⊢[PRAAx] le one V) (hY : Γ ⊢[PRAAx] le one Y)
    (huv : Γ ⊢[PRAAx] lt U V) (hxy : Γ ⊢[PRAAx] le X Y)
    (hgap : Γ ⊢[PRAAx] le V (succ S*monus V U)) (hm : Γ ⊢[PRAAx] le Q m)
    (cap : Γ ⊢[PRAAx] bounded (radiusPoint m Q) C one)
    (nearZ : Γ ⊢[PRAAx] distanceBounded (coarseGap S (radiusPoint U V)) (radiusPoint m Q) E S)
    (nearG : Γ ⊢[PRAAx] distanceBounded (coarseGap S (radiusPoint X Y)) (radiusPoint A one) F S) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint (monus V U*Y) (monus (V*Y) (U*X)))
      (radiusPoint m (m+A*Q)) (factorCost A C E F) S := by
  let z := radiusPoint U V
  let t := radiusPoint X Y
  let left := coarseGap S z
  let right := radiusPoint m Q
  let D := coarseGap S (qmul z t)
  let R := radiusPoint (m+A*Q) Q
  let g := coarseGap S t
  let a := radiusPoint A one
  let G := monus (V*Y) (U*X)
  have hVY : Γ ⊢[PRAAx] le one (V*Y) := positive_product _ _ hV hY
  have hz : Γ ⊢[PRAAx] GaussianRationalHorner.canonical z := ofGaussian_canonical _ _ hV
  have nearZunit := distance_radius_mono_den (le_refl one) hS nearZ
  have leftCap : Γ ⊢[PRAAx] bounded left (E+C) one := norm_from_distance_same (le_refl one) nearZunit cap
  have nearOne := gap_unit_distance S z (E+C) hS leftCap
  have changeProd := product_distance g a z qone F (E+C) S one A hS nearG nearOne
    (unit_radius U V hV (le_of_lt huv)) (radius_bounded A one (le_refl one))
  have prod := distance_congr (GaussianRationalPowerAlgebra.qmul_commutative g z) (qmul_one_right a (ofGaussian_canonical _ _ (le_refl one)))
    (congrAdd (Common.mul_one_right F) (.eqRefl _)) (.eqRefl S) changeProd
  have readR : Γ ⊢[PRAAx] qadd right a ≐ R :=
    (qadd_congr (.eqRefl right) ((radius_rescale A one Q (le_refl one) hQ).eqSymm.eqTrans
      (radius_congr (.eqRefl _) (one_mul Q)))).eqTrans (radius_add_same _ _ Q hQ)
  have nearD : Γ ⊢[PRAAx] distanceBounded D R (E+(F+A*(E+C))) S :=
    distance_congr (coarse_gap_product S z t hz).eqSymm readR (.eqRefl _) (.eqRefl S)
      (sum_distance left right (qmul z g) a E (F+A*(E+C)) S hS nearZ prod)
  have hgapD : Γ ⊢[PRAAx] le (V*Y) (succ S*G) :=
    le_trans (le_congr (.eqRefl _) (mul_assoc (succ S) (monus V U) Y) (mul_le_mul_right Y hgap))
      (mul_le_mul_left (succ S) (gap_covers_common_mass U V X Y (le_of_lt huv) hxy))
  have Dread : Γ ⊢[PRAAx] D ≐ radiusPoint (succ S*G) (V*Y) :=
    (qmul_congr (.eqRefl _) (qsub_congr (.eqRefl qone) (radius_multiply U V X Y hV hY))).eqTrans
      (coarse_gap_radius S (U*X) (V*Y) hVY (Common.mul_le_mul (le_of_lt huv) hxy))
  have loD : Γ ⊢[PRAAx] lower D one one := lower_congr Dread.eqSymm (.eqRefl _) (.eqRefl _) (unit_floor _ _ hVY hgapD)
  have hR : Γ ⊢[PRAAx] le Q (m+A*Q) := le_trans hm (le_add_right _ _)
  have loR : Γ ⊢[PRAAx] lower R one one := unit_floor _ _ hQ hR
  have near := quotient_distance left right D R E (E+(F+A*(E+C))) one one C S
    (le_refl one) (le_refl one) hS loD loR cap nearZ nearD
  exact distance_congr (factor_at_coarse_gaps S U V X Y hV hY huv hxy)
    (summed_rate_quotient A m Q hQ (le_trans hQ hR)) (by unfold factorCost; ipra_ring) (.eqRefl S) near

/-- This cost depends on the physical scale and the node index. It
can be chosen before the finer rational observations are computed. -/
def literalFactorCost (A i : PTm n) : PTm n := factorCost A (one+A*i) (nodeGapCost A i) (A*A)

/-- Compare the original literal prime negative suffix at every
physical mesh node to `t/(1+t)`, with its coarse geometric error. -/
theorem literal_negative_rate_against_physical (a S Q M L K i : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hQ : Γ ⊢[PRAAx] le one Q)
    (hM : Γ ⊢[PRAAx] le one M) (hL : Γ ⊢[PRAAx] le (M*succ S) L)
    (hK : Γ ⊢[PRAAx] le one K) (small : Γ ⊢[PRAAx] le (pw a (num 3)) (S*Q)) :
    let A := pw a (num 3)
    let Z := harmonicSlope a S M L
    let F := fact L
    let U := nodeNumerator S Z F Q K i
    let V := nodeDenominator S Z F Q K i
    let X := pw S A
    let Y := pw (succ S) A
    let m := Q+A*i
    let b := A*Q
    Γ ⊢[PRAAx] distanceBounded (radiusPoint (monus V U*Y) (monus (V*Y) (U*X)))
      (radiusPoint m (b+m)) (literalFactorCost A i) S := by
  intro A Z F U V X Y m b
  let u := multiplier Z F Q K
  let z := qmul (radiusPoint S (succ S)) (power u i)
  have hF : Γ ⊢[PRAAx] le one F := factorial_positive L
  have ratio := node_ratio S Z F Q K i hS hF hQ
  have huv : Γ ⊢[PRAAx] lt U V := ratio.andE₂.andE₁
  have hV : Γ ⊢[PRAAx] le one V := le_trans ratio.andE₁ (le_of_lt huv)
  have hY : Γ ⊢[PRAAx] le one Y := pw_one_le (Common.one_le_succ S) A
  have hxy : Γ ⊢[PRAAx] le X Y := pw_le_pw A (le_succ_self S)
  have hgap := node_gap_budget S Z F Q K i hF hQ
  have cap : Γ ⊢[PRAAx] bounded (radiusPoint m Q) (one+A*i) one := by
    apply bounded_radius_mono _ _ _ _ _ hQ (le_refl one) _ (radius_bounded m Q hQ)
    have k := le_congr (Common.mul_one_right (A*i)) (.eqRefl _) (mul_le_mul_left (A*i) hQ)
    exact le_congr (Common.mul_one_right m).eqSymm (by ipra_ring) (Common.add_le_add (le_refl Q) k)
  have read : Γ ⊢[PRAAx] coarseGap S z ≐ coarseGap S (radiusPoint U V) :=
    qmul_congr (.eqRefl _) (qsub_congr (.eqRefl qone) ratio.andE₂.andE₂)
  have near := distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (node_gap_against_physical a S Q M L K i hS hQ hM hL hK small)
  exact distance_congr (.eqRefl _) (radius_congr (.eqRefl m) (add_comm m b)) (.eqRefl _) (.eqRefl _)
    (negative_rate_against_physical S U V X Y A m Q (one+A*i) (nodeGapCost A i) (A*A) hS hQ hV hY huv hxy
      hgap (le_add_right _ _) cap near (growth_gap_against_exponent S A hS))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalNegativeRate

import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianGeometricPowerComparison
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRadiusBounds
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalGeometricGap
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRadiusLowerBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalRateGap
import IPRADerivations.Analysis.Geometry.GeometricBounds.RationalGeometricSuffixFactors
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! The normalized negative prime suffix has the physical factor
`t/(1+t)` at the original positive mesh node. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalNegativeRate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGeometricPowerComparison (growth_gap_against_exponent)
open GaussianRationalGeometricGap
  (coarseGap coarse_gap_distance coarse_gap_product coarse_gap_radius radius_chain)
open GaussianRadiusBounds (unit_radius)
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (harmonicSlope)
open GaussianDominantPairAlgebra
  (radiusPoint radius_bounded radius_congr radius_multiply)
open GaussianNaturalFraction (radius_add_same radius_rescale)
open GaussianNameArithmetic (product_distance sum_distance)
open GaussianNameReciprocal (reciprocal_congr)
open GaussianRationalHorner (ofGaussian_canonical qadd qmul)
open GaussianRationalLowerBounds (reciprocal_radius lower lower_congr radius_lower_one)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalQuotientPerturbation (quotient quotient_distance)
open GaussianRationalReciprocal (power qone)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_one_right)
open PrimeRemainderRationalRateGap (nodeGapCost node_gap_against_physical)
open RationalGeometricSuffixFactors (gap_covers_common_mass)
open SignedGammaExponentialRateStep (multiplier)
open SignedGammaRationalMeshBase (nodeDenominator nodeNumerator node_gap_budget node_ratio)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos
  have hVY : Γ ⊢[PRAAx] le one (V*Y) := by ipra_pos
  have hH : Γ ⊢[PRAAx] le one H := le_trans
    (by ipra_pos with [Common.one_le_monus_of_lt U V huv])
    (gap_covers_common_mass U V X Y (le_of_lt huv) hxy)
  have prod := radius_multiply (Γ := Γ) U V X Y hV hY
  have hle : Γ ⊢[PRAAx] le (U*X) (V*Y) := Common.mul_le_mul (le_of_lt huv) hxy
  have denom : Γ ⊢[PRAAx] coarseGap S (qmul z t) ≐ radiusPoint (B*H) (V*Y) :=
    (qmul_congr (.eqRefl C) (qsub_congr (.eqRefl qone) prod)).eqTrans
      (coarse_gap_radius S (U*X) (V*Y) hVY hle)
  have inv := (reciprocal_congr denom).eqTrans (reciprocal_radius (a := B*H) (by ipra_pos) hVY)
  have cancel := radius_rescale (G*Y) H (B*V) hH (by ipra_pos)
  exact (qmul_congr (coarse_gap_radius S U V hV (le_of_lt huv)) inv).eqTrans
    ((radius_multiply (B*G) V (V*Y) (B*H) hV (by ipra_pos)).eqTrans
      ((radius_congr (by unfold G; ipra_ring) (by unfold H; ipra_ring)).eqTrans cancel))

private theorem summed_rate_quotient (A m Q : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (hm : Γ ⊢[PRAAx] le one (m+A*Q)) :
    Γ ⊢[PRAAx] quotient (radiusPoint m Q) (radiusPoint (m+A*Q) Q) ≐ radiusPoint m (m+A*Q) :=
  (qmul_congr (.eqRefl _) (reciprocal_radius hm hq)).eqTrans
    (radius_chain m Q (m+A*Q) hq hm)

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
  have hVY : Γ ⊢[PRAAx] le one (V*Y) := by ipra_pos
  have hz : Γ ⊢[PRAAx] GaussianRationalHorner.canonical z := ofGaussian_canonical _ _ hV
  have leftCap : Γ ⊢[PRAAx] bounded left (E+C) one := by
    ipra_metric_chain [nearZ, cap] with [mul_le_mul_left E hS]
  have nearOne := distance_radius_mono_den hS (le_succ_self S) (coarse_gap_distance S z (E+C) leftCap)
  have changeProd := product_distance g a z qone F (E+C) S one A hS nearG nearOne
    (unit_radius U V hV (le_of_lt huv)) (radius_bounded A one (le_refl one))
  have prod : Γ ⊢[PRAAx] distanceBounded (qmul z g) a (F+A*(E+C)) S := by
    ipra_dist_congr changeProd with [GaussianRationalPowerAlgebra.qmul_commutative g z]
    exact qmul_one_right a (ofGaussian_canonical _ _ (le_refl one))
  have readR : Γ ⊢[PRAAx] qadd right a ≐ R :=
    (qadd_congr (.eqRefl right) ((radius_rescale A one Q (le_refl one) hQ).eqSymm.eqTrans
      (radius_congr (.eqRefl _) (one_mul Q)))).eqTrans (radius_add_same _ _ Q hQ)
  have nearD : Γ ⊢[PRAAx] distanceBounded D R (E+(F+A*(E+C))) S := by
    ipra_dist_congr (sum_distance left right (qmul z g) a E (F+A*(E+C)) S hS nearZ prod) with
      [coarse_gap_product S z t hz, readR]
  have hgapD : Γ ⊢[PRAAx] le (V*Y) (succ S*G) := by
    ipra_le! with [mul_le_mul_right Y hgap, mul_le_mul_left (succ S) (gap_covers_common_mass U V X Y (le_of_lt huv) hxy)]
  have Dread : Γ ⊢[PRAAx] D ≐ radiusPoint (succ S*G) (V*Y) :=
    (qmul_congr (.eqRefl _) (qsub_congr (.eqRefl qone) (radius_multiply U V X Y hV hY))).eqTrans
      (coarse_gap_radius S (U*X) (V*Y) hVY (Common.mul_le_mul (le_of_lt huv) hxy))
  have loD : Γ ⊢[PRAAx] lower D one one := lower_congr Dread.eqSymm (.eqRefl _) (.eqRefl _) (radius_lower_one hVY hgapD)
  have hR : Γ ⊢[PRAAx] le Q (m+A*Q) := le_trans hm (le_add_right _ _)
  have loR : Γ ⊢[PRAAx] lower R one one := radius_lower_one hQ hR
  have near := quotient_distance left right D R E (E+(F+A*(E+C))) one one C S
    (le_refl one) (le_refl one) hS loD loR cap nearZ nearD
  ipra_dist_congr near with
    [factor_at_coarse_gaps S U V X Y hV hY huv hxy, summed_rate_quotient A m Q hQ (by ipra_pos with [hR])]
    using [factorCost]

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
  have hF : Γ ⊢[PRAAx] le one F := by ipra_pos
  have ratio := node_ratio S Z F Q K i hS hF hQ
  have huv : Γ ⊢[PRAAx] lt U V := ratio.andE₂.andE₁
  have hV : Γ ⊢[PRAAx] le one V := le_trans ratio.andE₁ (le_of_lt huv)
  have hY : Γ ⊢[PRAAx] le one Y := by ipra_pos
  have hxy : Γ ⊢[PRAAx] le X Y := pw_le_pw A (le_succ_self S)
  have hgap := node_gap_budget S Z F Q K i hF hQ
  have cap : Γ ⊢[PRAAx] bounded (radiusPoint m Q) (one+A*i) one := by
    ipra_radius_mono radius_bounded m Q hQ with [mul_le_mul_left (A*i) hQ] using [m]
  have read : Γ ⊢[PRAAx] coarseGap S z ≐ coarseGap S (radiusPoint U V) :=
    qmul_congr (.eqRefl _) (qsub_congr (.eqRefl qone) ratio.andE₂.andE₂)
  have near : Γ ⊢[PRAAx] distanceBounded (coarseGap S (radiusPoint U V)) (radiusPoint m Q) (nodeGapCost A i) S := by
    ipra_dist_congr (node_gap_against_physical a S Q M L K i hS hQ hM hL hK small) with [read]
  ipra_dist_congr (negative_rate_against_physical S U V X Y A m Q (one+A*i) (nodeGapCost A i) (A*A)
    hS hQ hV hY huv hxy hgap (le_add_right _ _) cap near (growth_gap_against_exponent S A hS)) with
    [radius_congr (.eqRefl m) (add_comm m b)]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalNegativeRate

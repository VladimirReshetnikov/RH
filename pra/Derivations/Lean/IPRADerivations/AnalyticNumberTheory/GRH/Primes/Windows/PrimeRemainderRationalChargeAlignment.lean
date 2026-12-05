import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalChargeMass
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalRateGap

/-! The literal finite charges use the inverse gap of their own node.
This inverse stays uniformly separated from zero in the coarse units. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalChargeAlignment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (harmonicSlope)
open GaussianDominantPairAlgebra
  (radiusPoint radius_bounded radius_congr radius_multiply radius_numerator_norm radius_represents)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianNameReciprocal (inverse_distance reciprocal_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (power qone reciprocal)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open PrimeRemainderRationalChargeMass (gap_readback)
open PrimeRemainderRationalRateGap (coarseGap nodeGapCost node_gap_against_physical)
open PrimeRemainderZerothPoleComparison (radius_reciprocal)
open SignedGammaExponentialRateStep (multiplier)
open SignedGammaRationalMeshBase (nodeDenominator nodeNumerator node_gap_budget node_ratio)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unit_floor (U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) (hVU : Γ ⊢[PRAAx] le V U) :
    Γ ⊢[PRAAx] lower (radiusPoint U V) one one :=
  lower_from_representation _ _ V one one hV (le_refl one) (radius_represents U V hV)
    (le_congr (by ipra_ring) ((congrMul (.eqRefl _) (radius_numerator_norm U)).eqTrans (by ipra_ring)).eqSymm
      (Common.mul_le_mul hVU hVU))

/-- The original fixed mass divided by the current node gap tends to
1/t after the factor a³ used by the centered transform. -/
theorem inverse_mass_against_rate (A S U V b m E : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hS : Γ ⊢[PRAAx] le one S)
    (hV : Γ ⊢[PRAAx] le one V) (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one m)
    (huv : Γ ⊢[PRAAx] lt U V) (hGap : Γ ⊢[PRAAx] le V (succ S*monus V U))
    (hRate : Γ ⊢[PRAAx] le b (A*m))
    (near : Γ ⊢[PRAAx] distanceBounded (coarseGap S (radiusPoint U V)) (radiusPoint (A*m) b) E S) :
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint A (succ S)) (radiusPoint V (monus V U)))
      (radiusPoint b m) (A*E) S := by
  let G := monus V U
  let W := succ S*G
  let X := coarseGap S (radiusPoint U V)
  let Y := radiusPoint (A*m) b
  let Z := radiusPoint A one
  have hG : Γ ⊢[PRAAx] le one G := Common.one_le_monus_of_lt U V huv
  have hB : Γ ⊢[PRAAx] le one (succ S) := Common.one_le_succ S
  have hW : Γ ⊢[PRAAx] le one W := positive_product _ _ hB hG
  have hAM : Γ ⊢[PRAAx] le one (A*m) := positive_product _ _ hA hm
  have x : Γ ⊢[PRAAx] X ≐ radiusPoint W V :=
    (qmul_congr (.eqRefl _) (gap_readback U V hV (le_of_lt huv))).eqTrans
      ((radius_multiply (succ S) one G V (le_refl one) hV).eqTrans
        (radius_congr (.eqRefl W) (one_mul V)))
  have loX : Γ ⊢[PRAAx] lower X one one :=
    lower_congr x.eqSymm (.eqRefl _) (.eqRefl _) (unit_floor W V hV hGap)
  have loY : Γ ⊢[PRAAx] lower Y one one := unit_floor (A*m) b hb hRate
  have reciprocalNear := inverse_distance X Y one E S (le_refl one) hS loX loY near
  have scaled := distance_mul_left_one hS (radius_bounded A one (le_refl one)) reciprocalNear
  have left : Γ ⊢[PRAAx] qmul Z (reciprocal X) ≐ qmul (radiusPoint A (succ S)) (radiusPoint V G) :=
    (qmul_congr (.eqRefl Z) ((reciprocal_congr x).eqTrans (radius_reciprocal W V hW hV))).eqTrans
      ((radius_multiply A one V W (le_refl one) hW).eqTrans
        ((radius_congr (.eqRefl _) (one_mul W)).eqTrans (radius_multiply A (succ S) V G hB hG).eqSymm))
  have right : Γ ⊢[PRAAx] qmul Z (reciprocal Y) ≐ radiusPoint b m :=
    (qmul_congr (.eqRefl Z) (radius_reciprocal (A*m) b hAM hb)).eqTrans
      ((radius_multiply A one b (A*m) (le_refl one) hAM).eqTrans
        ((radius_congr (mul_comm A b) ((one_mul _).eqTrans (mul_comm A m))).eqTrans
          (radius_rescale b m A hm hA)))
  exact distance_congr left right (by ipra_ring) (.eqRefl S) scaled

/-- Read the actual inverse mass at every original rational node as
the inverse of its physical parameter 1/a³+i/Q, with a coarse error. -/
theorem literal_inverse_mass_at_node (a S Q M L K i : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S) (hQ : Γ ⊢[PRAAx] le one Q)
    (hM : Γ ⊢[PRAAx] le one M) (hL : Γ ⊢[PRAAx] le (M*succ S) L)
    (hK : Γ ⊢[PRAAx] le one K) (small : Γ ⊢[PRAAx] le (pw a (num 3)) (S*Q)) :
    let A := pw a (num 3)
    let Z := harmonicSlope a S M L
    let F := fact L
    let U := nodeNumerator S Z F Q K i
    let V := nodeDenominator S Z F Q K i
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint A (succ S)) (radiusPoint V (monus V U)))
      (radiusPoint (A*Q) (Q+A*i)) (A*nodeGapCost A i) S := by
  intro A Z F U V
  let u := multiplier Z F Q K
  let z := qmul (radiusPoint S (succ S)) (power u i)
  let m := Q+A*i
  let b := A*Q
  have hA : Γ ⊢[PRAAx] le one A := pw_one_le ha (num 3)
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive L
  have hb : Γ ⊢[PRAAx] le one b := positive_product _ _ hA hQ
  have hm : Γ ⊢[PRAAx] le one m := le_trans hQ (le_add_right _ _)
  have hRate : Γ ⊢[PRAAx] le b (A*m) := mul_le_mul_left A (le_add_right _ _)
  have ratio := node_ratio S Z F Q K i hS hF hQ
  have hV : Γ ⊢[PRAAx] le one V := le_trans ratio.andE₁ (le_of_lt ratio.andE₂.andE₁)
  have x : Γ ⊢[PRAAx] coarseGap S z ≐ coarseGap S (radiusPoint U V) :=
    qmul_congr (.eqRefl _) (qsub_congr (.eqRefl qone) ratio.andE₂.andE₂)
  have y : Γ ⊢[PRAAx] radiusPoint (A*m) b ≐ radiusPoint m Q :=
    (radius_congr (mul_comm A m) (mul_comm A Q)).eqTrans (radius_rescale m Q A hQ hA)
  have near : Γ ⊢[PRAAx] distanceBounded (coarseGap S (radiusPoint U V)) (radiusPoint (A*m) b)
      (nodeGapCost A i) S :=
    distance_congr x y.eqSymm (.eqRefl _) (.eqRefl _)
      (node_gap_against_physical a S Q M L K i hS hQ hM hL hK small)
  exact inverse_mass_against_rate A S U V b m (nodeGapCost A i) hA hS hV hb hm ratio.andE₂.andE₁
    (node_gap_budget S Z F Q K i hF hQ) hRate near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalChargeAlignment

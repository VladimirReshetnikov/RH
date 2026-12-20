import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalGeometricGap
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalRateGap

/-! The literal finite charges use the inverse gap of their own node.
This inverse stays uniformly separated from zero in the coarse units. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalChargeAlignment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalGeometricGap (inverse_mass_against_rate coarseGap)
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (harmonicSlope)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianNaturalFraction (radius_rescale)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (power qone)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open PrimeRemainderRationalRateGap (nodeGapCost node_gap_against_physical)
open SignedGammaExponentialRateStep (multiplier)
open SignedGammaRationalMeshBase (nodeDenominator nodeNumerator node_gap_budget node_ratio)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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

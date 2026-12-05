import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothCenterComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderIndependentEulerName

/-! The original finite zeroth centered transform and the real
projection of the independently sampled centered Euler name. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothProjectedEulerName

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (Data)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianFastValueCut (exponent)
open GaussianGammaRealValues (projection projection_distance)
open GaussianNameEquivalence (cross_diagonal_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderCenterObservation (withCenterObservation)
open PrimeRemainderCenteredName (cube loss nodeNameData observationPrecision)
open PrimeRemainderEulerMeanAlignment (principalPrecision)
open PrimeRemainderEulerMeanRows (strictRightEulerMean)
open PrimeRemainderEulerPoleCharge (chargedMoment poleCharge)
open PrimeRemainderIndependentEulerName (first_charged_against_name)
open PrimeRemainderRealMean (rowPrecision)
open PrimeRemainderRealMeanName (source)
open PrimeRemainderZerothCenterComparison (center_charge_comparison stored_center_distance)
open PrimeRemainderZerothCenteredEuler (finiteTransform pay_transform_rate)
open PrimeRemainderZerothCenteredReadback (centerSample slopeSample terminalData)
open PrimeRemainderZerothChargeBounds (constantMass linearMass)
open PrimeRemainderZerothPrimeMass (normalizedPrimeMass)
open PrimeRemainderZerothProjection (finite_against_projected_charged projection_readback)
open PrincipalRightVaryingMomentName (input nameF)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original stored finite center incurs its rounding and
geometric-tail errors in the same real coordinate. -/
theorem stored_center_charge (data : Data) (z : PTm 1) (M r v x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hH : Γ ⊢[PRAAx] le (scalarAt data.grid.denominator x*v) (scalarAt data.horizon x))
    (hFact : Γ ⊢[PRAAx] le (unit r) (fact (scalarAt data.arithmetic.horizon x)))
    (hPay : Γ ⊢[PRAAx] le (M*unit r) (unit v))
    (hNorm : Γ ⊢[PRAAx] bounded (centerSample (withCenterObservation data z) x) M one) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (centerSample (withCenterObservation data z) x) (constantMass data.grid data.horizon x))
      (projection (scalarAt z x)) two (unit r) := by
  let F := fact (scalarAt data.arithmetic.horizon x)
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive _
  have near := distance_radius_mono _ _ _ _ one (unit r) hF (unit_positive r)
    (le_congr (one_mul _).eqSymm (one_mul _).eqSymm hFact)
    (stored_center_distance data z x)
  exact center_charge_comparison (withCenterObservation data z) _ M r v x hS hH hNorm hPay
    (distance_congr (.eqRefl _) (projection_readback (scalarAt z x)).eqSymm (.eqRefl _) (.eqRefl _) near)

/-- At a paid first cubic node, the original cleared signed zeroth
moment converges to the real projection of the centered Euler name.
The two finite center readings come from the same Gaussian observation. -/
theorem finite_against_centered_euler_name (data : Data) (r u p s t J C x : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hOrder : Γ ⊢[PRAAx] scalarAt data.grid.order x ≐ zero) :
    let a := scalarAt data.grid.scale x
    let q := scalarAt data.arithmetic.modulus x
    let d := scalarAt data.arithmetic.twist x
    let b := cube a
    let w := succ (succ r)
    let v := observationPrecision w a
    let R := ap2 nameF t (input q (succ b) b zero zero b zero)
    let E := strictRightEulerMean s q d b one R
    (Γ ⊢[PRAAx] source q d J b one) →
    (Γ ⊢[PRAAx] le w p) →
    (Γ ⊢[PRAAx] le (rowPrecision (succ v) q) s) →
    (Γ ⊢[PRAAx] le (principalPrecision (succ v) q b) t) →
    (Γ ⊢[PRAAx] le (w+binaryLength (num 5*b)) u) →
    (Γ ⊢[PRAAx] distanceBounded C
      (ap2 PrimeRemainderCenterName.nameF (exponent (loss a) p) (PrimeRemainderCenterName.data q d J))
      one (unit v)) →
    (Γ ⊢[PRAAx] distanceBounded (normalizedPrimeMass data.grid data.horizon (terminalData data) x)
      (qmul (radiusPoint b (succ b)) E) one (unit u)) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (slopeSample data x) (linearMass data.grid data.horizon x))
      (poleCharge q b one) two (unit u)) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (centerSample data x) (constantMass data.grid data.horizon x))
      (projection C) two (unit u)) →
    (Γ ⊢[PRAAx] distanceBounded (finiteTransform data x)
      (projection (ap2 PrimeRemainderCenteredEulerName.nameF p (nodeNameData q d J a one))) one (unit r)) := by
  intro a q d b w v R E hs hP hS hT hLoss hC hPrime hPole hCenter
  let X := nodeNameData q d J a one
  let F := finiteTransform data x
  let V := projection (chargedMoment q a one E C)
  let Y := projection (ap2 PrimeRemainderCenteredName.nameF p X)
  let Z := projection (ap2 PrimeRemainderCenteredEulerName.nameF p X)
  have hW : Γ ⊢[PRAAx] le one (unit w) := unit_positive w
  have hU : Γ ⊢[PRAAx] le one (unit p) := unit_positive p
  have first : Γ ⊢[PRAAx] distanceBounded F V one (unit w) :=
    pay_transform_rate a w u _ _ hLoss
      (finite_against_projected_charged data E C u x ha hs.andE₁.andE₁ hOrder hPrime hPole hCenter)
  have second : Γ ⊢[PRAAx] distanceBounded V Y one (unit w) :=
    projection_distance _ _ _ _ hW (first_charged_against_name w p s t q d J a C ha hs hP hS hT hC)
  have names := PrimeRemainderCenteredEulerName.equivalent_at_node q d J a one ha hs
  have upper : Γ ⊢[PRAAx] le (unit w) (unit p) := pw_le_pw_exp (Common.one_le_succ one) hP
  have third : Γ ⊢[PRAAx] distanceBounded Y Z two (unit w) :=
    distance_radius_mono _ _ _ _ _ _ hU hW (mul_le_mul_left two upper)
      (distance_symmetric _ _ _ _ hU (projection_distance _ _ _ _ hU (cross_diagonal_at p names)))
  have total := distance_triangle_same _ _ _ _ _ _ hW
    (distance_triangle_same _ _ _ _ _ _ hW first second) third
  have paid : Γ ⊢[PRAAx] (one+one+two)*unit r ≐ one*unit w := by
    have e : Γ ⊢[PRAAx] unit w ≐ (unit r*two)*two :=
      (pw_succ two (succ r)).eqTrans (congrMul (pw_succ two r) (.eqRefl _))
    exact (by ipra_ring : Γ ⊢[PRAAx] (one+one+two)*unit r ≐ (unit r*two)*two).eqTrans
      (e.eqSymm.eqTrans (one_mul _).eqSymm)
  exact distance_radius_mono _ _ _ _ _ _ hW (unit_positive r)
    (le_congr paid.eqSymm (.eqRefl _) (le_refl _)) total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothProjectedEulerName

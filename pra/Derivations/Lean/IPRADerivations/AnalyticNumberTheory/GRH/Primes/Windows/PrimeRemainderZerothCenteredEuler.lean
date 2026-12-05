import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothCenteredReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothPoleComparison

/-! Combine the original normalized finite zeroth prime, linear and
constant columns at the first cubic node. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothCenteredEuler

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeMoment (Data harmonicSlope withHarmonicSlope)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radius_congr radiusPoint)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRootAdequacySchedule (binary_power_budget)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderCenteredTransform (rateAt)
open PrimeRemainderEulerPoleCharge (chargedMoment poleCharge)
open PrimeRemainderZerothCenteredReadback
  (centerSample normalizedCentered normalized_centered_readback slopeSample terminalData)
open PrimeRemainderZerothChargeBounds (constantMass linearMass)
open PrimeRemainderZerothPoleComparison (linear_charge_against_pole radius_reciprocal shifted_reciprocal)
open PrimeRemainderZerothPrimeMass (normalizedPrimeMass)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def finiteTransform (data : Data) (x : PTm n) : PTm n :=
  quotient (normalizedCentered data x) (rateAt (scalarAt data.grid.scale x) one)

theorem harmonic_slope_at (data : Data) (x : PTm n) :
    scalarAt (withHarmonicSlope data).logSlope x =
      harmonicSlope (scalarAt data.grid.scale x) (scalarAt data.grid.denominator x)
        (scalarAt data.arithmetic.mesh x) (scalarAt data.arithmetic.horizon x) := by
  simp only [withHarmonicSlope,harmonicSlope,scalarAt,PTm.subst_mul,PTm.subst_monus,subst_ap2,
    PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

/-- The three independently controlled finite columns enter the same
original zeroth transform, with the single inverse cubic rate loss. -/
theorem finite_transform_against_charged (data : Data) (E C r x : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hOrder : Γ ⊢[PRAAx] scalarAt data.grid.order x ≐ zero) :
    let a := scalarAt data.grid.scale x
    let q := scalarAt data.arithmetic.modulus x
    let b := pw a (num 3)
    let U := unit r
    (Γ ⊢[PRAAx] distanceBounded (normalizedPrimeMass data.grid data.horizon (terminalData data) x)
      (qmul (radiusPoint b (succ b)) E) one U) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (slopeSample data x) (linearMass data.grid data.horizon x))
      (poleCharge q b one) two U) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (centerSample data x) (constantMass data.grid data.horizon x)) C two U) →
    (Γ ⊢[PRAAx] distanceBounded (finiteTransform data x) (chargedMoment q a one E C) (num 5*b) U) := by
  intro a q b U hPrime hPole hCenter
  let P := normalizedPrimeMass data.grid data.horizon (terminalData data) x
  let L := qmul (slopeSample data x) (linearMass data.grid data.horizon x)
  let W := qmul (centerSample data x) (constantMass data.grid data.horizon x)
  let V := radiusPoint b (succ b)
  let K := poleCharge q b one
  let A := radiusPoint b one
  let N := qsub (qsub P L) W
  let M := qsub (qsub (qmul V E) K) C
  have hb : Γ ⊢[PRAAx] le one b := pw_one_le ha (num 3)
  have hU : Γ ⊢[PRAAx] le one U := unit_positive r
  have near := difference_distance (qsub P L) (qsub (qmul V E) K) W C (one+two) two U hU
    (difference_distance P (qmul V E) L K one two U hU hPrime hPole) hCenter
  have amplified := distance_mul_left_one hU (radius_bounded b one (le_refl _)) near
  have inv : Γ ⊢[PRAAx] GaussianRationalReciprocal.reciprocal (rateAt a one) ≐ A :=
    radius_reciprocal one b (le_refl _) hb
  have original : Γ ⊢[PRAAx] finiteTransform data x ≐ qmul A N :=
    (qmul_congr (normalized_centered_readback data x hq hOrder) inv).eqTrans (qmul_commutative N A)
  have shift : Γ ⊢[PRAAx] quotient E (GaussianRationalHorner.qadd GaussianRationalReciprocal.qone (rateAt a one)) ≐ qmul V E :=
    (qmul_congr (.eqRefl E) (shifted_reciprocal b hb)).eqTrans (qmul_commutative E V)
  have charge : Γ ⊢[PRAAx] chargedMoment q a one E C ≐ qmul A M :=
    (qmul_congr (qsub_congr (qsub_congr shift (.eqRefl _)) (.eqRefl _)) inv).eqTrans (qmul_commutative M A)
  exact distance_congr original.eqSymm charge.eqSymm (by ipra_ring) (.eqRefl _) amplified

/-- The common input precision required to absorb the complete inverse
rate loss is computed directly from the original scale. -/
theorem pay_transform_rate (a r u A B : PTm n)
    (h : Γ ⊢[PRAAx] le (r+binaryLength (num 5*pw a (num 3))) u)
    (near : Γ ⊢[PRAAx] distanceBounded A B (num 5*pw a (num 3)) (unit u)) :
    Γ ⊢[PRAAx] distanceBounded A B one (unit r) := by
  have paid := le_trans (binary_power_budget (num 5*pw a (num 3)) r)
    (pw_le_pw_exp (Common.one_le_succ one) h)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive u) (unit_positive r)
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid) near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothCenteredEuler

import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianGeometricMoments
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeLiteralChart
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMeshChargePayment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalChargeAlignment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalModelCharges
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothProjection

/-! Uniform finite payments for the stored real center and harmonic
pole at the proper rational nodes of the original sampled moment. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeMeshCharges

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGeometricMoments (inverseMass inverse_mass_bound)
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (Data harmonicSlope withHarmonicSlope)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianGammaRealValues (projection)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den)
open GaussianRationalHorner (qmul)
open GaussianRationalL1 (baseBound initial_bounded)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianSignedObservationReadback (realProjection)
open PrimeRemainderCenterObservation (withCenterObservation)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement)
open PrimeRemainderMeshChargePayment (chargeTarget chargeFloor inverseError coarse_payments terminal_payments)
open PrimeRemainderNamedMeshClock (clock)
open PrimeRemainderRationalChargeAlignment (literal_inverse_mass_at_node)
open PrimeRemainderRationalModelCharges (scaled_center_against_named scaled_harmonic_against_pole)
open PrimeRemainderRationalModelComposition (scaledCenter scaledHarmonic)
open PrimeRemainderRationalPhysicalEntryFold (physicalNumerator physicalDenominator)
open PrimeRemainderSignedLocalMean (meanFactor)
open PrimeRemainderZerothCenterComparison (stored_center_distance)
open PrimeRemainderZerothChargeSchedule (centerCap stored_center_cap)
open PrimeRemainderZerothGridSchedule (horizonRatio)
open PrimeRemainderZerothProjection (projection_readback)
open RationalIntegerNormalization (positivePart)
open RationalSupMetric (denominatorOf numeratorOf)
open SignedGammaComputedMesh (precision)
open SignedGammaLiteralNodeClock (powerClock)
open SignedGammaNamedExponentialRate (cutoff cutoff_positive)
open SignedGammaRationalMeshBase (node_gap_budget node_ratio)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem center_projection_cap (z : PTm n) :
    Γ ⊢[PRAAx] bounded (projection z) (centerCap z) one := by
  let v := realProjection z
  let B := denominatorOf (baseBound v)
  let C := positivePart (numeratorOf (baseBound v))
  have hB : Γ ⊢[PRAAx] le one B := RationalArgmin.denominator_positive _
  have cross : Γ ⊢[PRAAx] le (C*one) (succ C*B) :=
    Common.mul_le_mul (le_succ_self C) hB
  exact bound_congr (projection_readback z).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono v C B (succ C) one hB (le_refl one) cross (initial_bounded v))

/-- A supplied uniform cap for the original projected and stored center
pays the charges at every vertex. -/
theorem stored_charges_at_mesh_vertex_with_bound (data : Data) (z : PTm 1) (x Q l r target K D j W : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hQ : Γ ⊢[PRAAx] le one Q) (hD : Γ ⊢[PRAAx] le one D)
    (hFine : Γ ⊢[PRAAx] le (pw (scalarAt data.grid.scale x) (num 3)) Q)
    (hj : Γ ⊢[PRAAx] le j K)
    (hMesh : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.mesh x))
    (hBlock : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*succ (scalarAt data.grid.denominator x))
      (scalarAt data.arithmetic.horizon x))
    (hRound : Γ ⊢[PRAAx] le D (fact (scalarAt data.arithmetic.horizon x))) :
    let g := withCenterObservation data z
    let a := scalarAt data.grid.scale x
    let S := scalarAt data.grid.denominator x
    let q := scalarAt data.arithmetic.modulus x
    let A := pw a (num 3)
    let C := scalarAt z x
    let T := horizonRatio A r target
    let N := scalarAt data.horizon x
    let τ := precision g.grid g.horizon (sourcePos g) (sourceNeg g) x Q
    let L := RationalHarmonicInterval.horizon (succ S) S (mesh l)
    let U := physicalNumerator g.grid x Q l L τ j
    let V := physicalDenominator g.grid x Q l L τ j
    let w := radiusPoint U V
    let R := radiusPoint (meshBase a Q) (meshIncrement a one Q j)
    (Γ ⊢[PRAAx] GaussianRationalMetric.bounded (PrimeRemainderZerothCenteredReadback.centerSample g x) W one) →
    (Γ ⊢[PRAAx] GaussianRationalMetric.bounded (projection C) W one) →
    (Γ ⊢[PRAAx] le (chargeTarget A W D) target) →
    (Γ ⊢[PRAAx] le (chargeFloor A D K) S) →
    (Γ ⊢[PRAAx] le (S*T) N) →
    (Γ ⊢[PRAAx] le N (S*succ T)) →
    (Γ ⊢[PRAAx] distanceBounded (scaledCenter g x w) (qmul (projection C) R) (one+A+W) D ⋏
      distanceBounded (scaledHarmonic g x w) (qmul (meanFactor q) (qmul R R)) two D) := by
  intro g a S q A C T N τ L U V w R hStored hProjected hTarget hCoarse hN hUpper
  let M := mesh l
  let Z := harmonicSlope a S M L
  let nodeClock := clock S a Q (succ (scalarAt g.grid.order x)) τ+
    powerClock Z (succ (scalarAt g.grid.order x)) τ
  let k := cutoff Z nodeClock
  have hM : Γ ⊢[PRAAx] le one M :=
    GammaEulerConstantName.mesh_positive (GaussianHarmonicLogarithmName.clock l)
  have hL : Γ ⊢[PRAAx] le (M*succ S) L :=
    RationalHarmonicInterval.left_horizon (succ S) S M
  have hF := GammaEulerMesh.factorial_positive (Γ := Γ) L
  have hK := cutoff_positive (Γ := Γ) Z nodeClock
  have hSmall : Γ ⊢[PRAAx] le A (S*Q) :=
    le_trans hFine (le_congr (one_mul Q) (.eqRefl _) (mul_le_mul_right Q hS))
  have ratio := node_ratio S Z (fact L) Q k j hS hF hQ
  have uv : Γ ⊢[PRAAx] lt U V := ratio.andE₂.andE₁
  have hv : Γ ⊢[PRAAx] le one V := le_trans ratio.andE₁ (le_of_lt uv)
  have gap := node_gap_budget S Z (fact L) Q k j hF hQ
  have b : Γ ⊢[PRAAx] meshBase a Q ≐ A*Q := .eqRefl _
  have m : Γ ⊢[PRAAx] meshIncrement a one Q j ≐ Q+A*j := by
    dsimp only [meshIncrement,A]
    ipra_ring
  have hRate : Γ ⊢[PRAAx] le (meshBase a Q) (A*meshIncrement a one Q j) :=
    le_congr b.eqSymm (congrMul (.eqRefl A) m.eqSymm) (mul_le_mul_left A (le_add_right Q (A*j)))
  have hDisp : Γ ⊢[PRAAx] le one (meshIncrement a one Q j) :=
    le_trans hQ (le_congr (.eqRefl Q) m.eqSymm (le_add_right _ _))
  have hR : Γ ⊢[PRAAx] bounded R A one :=
    bounded_radius_mono _ _ _ _ _ hDisp (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) hRate) (radius_bounded _ _ hDisp)
  have near : Γ ⊢[PRAAx] distanceBounded (inverseMass A S U V) R (inverseError A j) S :=
    distance_congr (.eqRefl _) (GaussianDominantPairAlgebra.radius_congr b.eqSymm m.eqSymm)
      (.eqRefl _) (.eqRefl _) (literal_inverse_mass_at_node a S Q M L k j ha hS hQ hM hL hK hSmall)
  have hY := inverse_mass_bound A S U V uv gap
  have pay := coarse_payments A D K S j hj hCoarse
  have tails := terminal_payments A W D r target S N hS hTarget hUpper
  have nearFine : Γ ⊢[PRAAx] distanceBounded (inverseMass A S U V) R one D :=
    distance_radius_mono _ _ _ _ _ _ hS hD
      (le_congr (.eqRefl _) (one_mul S).eqSymm pay.andE₁) near
  have stored := distance_radius_mono_den hD hRound
    (distance_congr (.eqRefl _) (projection_readback C).eqSymm (.eqRefl _) (.eqRefl _)
      (stored_center_distance data z x))
  have center := scaled_center_against_named g x U V T R (projection C) W one W one one D
    hS hv uv gap hN hD hStored hProjected hY stored nearFine
    (le_congr (.eqRefl _) (one_mul _).eqSymm tails.andE₁)
  have readSlope : Γ ⊢[PRAAx] scalarAt g.logSlope x ≐
      harmonicSlope a S (scalarAt data.arithmetic.mesh x) (scalarAt data.arithmetic.horizon x) := by
    simp only [g,withCenterObservation,withHarmonicSlope,harmonicSlope,scalarAt,
      PTm.subst_mul,PTm.subst_monus,subst_ap2,PTm.subst_num,PTm.subst_succ,PTm.subst_zero,a,S]
    exact .eqRefl _
  have pole := scaled_harmonic_against_pole g x U V T (scalarAt data.arithmetic.mesh x) R
    (inverseError A j) one one D hq hS hMesh hBlock hv uv gap hN hD readSlope near hR
    (le_congr (.eqRefl _) (one_mul _).eqSymm tails.andE₂)
    (le_congr (.eqRefl _) (one_mul _).eqSymm pay.andE₂)
  have centerCost : Γ ⊢[PRAAx] one+(one*A+W*one) ≐ one+A+W := by ipra_ring
  exact .andI (distance_congr (.eqRefl _) (.eqRefl _) centerCost (.eqRefl _) center)
    (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) pole)

/-- The original center and pole have common fine precision and uniform
numerators at every vertex. The comparison uses the same finite
center observation as the one rounded into the original source. -/
theorem stored_charges_at_mesh_vertex (data : Data) (z : PTm 1) (x Q l r target K D j : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hQ : Γ ⊢[PRAAx] le one Q) (hD : Γ ⊢[PRAAx] le one D)
    (hFine : Γ ⊢[PRAAx] le (pw (scalarAt data.grid.scale x) (num 3)) Q)
    (hj : Γ ⊢[PRAAx] le j K)
    (hMesh : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.mesh x))
    (hBlock : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*succ (scalarAt data.grid.denominator x))
      (scalarAt data.arithmetic.horizon x))
    (hRound : Γ ⊢[PRAAx] le D (fact (scalarAt data.arithmetic.horizon x))) :
    let g := withCenterObservation data z
    let a := scalarAt data.grid.scale x
    let S := scalarAt data.grid.denominator x
    let q := scalarAt data.arithmetic.modulus x
    let A := pw a (num 3)
    let C := scalarAt z x
    let W := centerCap C
    let T := horizonRatio A r target
    let N := scalarAt data.horizon x
    let τ := precision g.grid g.horizon (sourcePos g) (sourceNeg g) x Q
    let L := RationalHarmonicInterval.horizon (succ S) S (mesh l)
    let U := physicalNumerator g.grid x Q l L τ j
    let V := physicalDenominator g.grid x Q l L τ j
    let w := radiusPoint U V
    let R := radiusPoint (meshBase a Q) (meshIncrement a one Q j)
    (Γ ⊢[PRAAx] le (chargeTarget A W D) target) →
    (Γ ⊢[PRAAx] le (chargeFloor A D K) S) →
    (Γ ⊢[PRAAx] le (S*T) N) →
    (Γ ⊢[PRAAx] le N (S*succ T)) →
    (Γ ⊢[PRAAx] distanceBounded (scaledCenter g x w) (qmul (projection C) R) (one+A+W) D ⋏
      distanceBounded (scaledHarmonic g x w) (qmul (meanFactor q) (qmul R R)) two D) := by
  intro g a S q A C W T N τ L U V w R
  exact stored_charges_at_mesh_vertex_with_bound data z x Q l r target K D j W
    ha hS hq hQ hD hFine hj hMesh hBlock hRound (stored_center_cap data z x) (center_projection_cap C)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeMeshCharges

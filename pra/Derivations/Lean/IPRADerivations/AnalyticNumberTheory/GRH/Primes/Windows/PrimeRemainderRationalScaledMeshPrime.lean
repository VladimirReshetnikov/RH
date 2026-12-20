import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianGeometricMoments
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalMeshPrime
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalObservedBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalScaledPrime
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalChargeAlignment

/-! The original physically scaled prime contribution at every
literal node approaches the matching variable finite Euler operand. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalScaledMeshPrime

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGeometricMoments (inverseMass inverse_mass_bound)
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (Data hData harmonicSlope)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderDirectTwistedColumn (twistCost)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderObservedEntryFold (Observation active_cutoff_le_full)
open PrimeRemainderRationalChargeAlignment (literal_inverse_mass_at_node)
open PrimeRemainderRationalEntrySchedule
  (coarseFloor coarse_floor_payments entryError entryPrecision entry_precision_payment rootPrecision)
open PrimeRemainderRationalMeshPrime (literal_mesh_prime_against_finite)
open PrimeRemainderRationalModelComposition (scaledPrime)
open PrimeRemainderRationalObservedBound (observedCap observed_mean_bound)
open PrimeRemainderRationalRateGap (nodeGapCost)
open PrimeRemainderRationalScaledPrime (scaled_prime_at_paid_rates)
open PrimeRemainderVariableFiniteEuler (observedMean)
open PrimeRemainderVariableFiniteEulerName (realRootClock)
open PrimeRemainderZerothGridSchedule (cutoffExponent horizonRatio)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open SignedGammaRationalMeshBase (nodeDenominator nodeNumerator node_gap_budget node_ratio)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def primeObservation (data : Data) : Observation :=
  ⟨data.grid,data.horizon,zero,zero,zero,zero,zero,data.grid.order⟩

private theorem observed_cap_le_entry_error (C : PTm n) :
    Γ ⊢[PRAAx] le (observedCap C) (entryError C) := by
  let B := binaryLength C
  let J := B*(twistCost+two)
  have small : Γ ⊢[PRAAx] le (two*B) (num 5*(num 8*C)) :=
    le_trans (mul_le_mul_left two (binary_length_correct C).andE₂)
      (le_of_eq_add (d := num 38*C) (by ipra_ring))
  exact le_congr (by dsimp only [B,J,observedCap]; ipra_ring) (.eqRefl _)
    (add_le_add_right J small)

/-- Prescribe the scale-paid prime precision on the fine mesh, then
pay the norm-dependent inverse error with the later coarse denominator.
The exact finite Euler observation uses precisely the active cutoff. -/
theorem literal_scaled_mesh_prime_against_finite
    (data : Data) (U V : PTm 1) (x Q j T M L K₀ p floor r target : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt data.horizon x))
    (hQ : Γ ⊢[PRAAx] le one Q) (hj : Γ ⊢[PRAAx] le j T)
    (hM : Γ ⊢[PRAAx] le one M)
    (hL : Γ ⊢[PRAAx] le (M*succ (scalarAt data.grid.denominator x)) L)
    (hK₀ : Γ ⊢[PRAAx] le one K₀)
    (hCut : Γ ⊢[PRAAx] le one (scalarAt (lastCutoff data.grid data.horizon) x))
    (hMesh : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.mesh x))
    (mesh : Γ ⊢[PRAAx] scalarAt data.arithmetic.mesh x ≐ GammaEulerConstantName.mesh p) :
    let a := scalarAt data.grid.scale x
    let S := scalarAt data.grid.denominator x
    let A := pw a (num 3)
    let X := scalarAt (lastCutoff data.grid (pred data.horizon)) x
    let b := A*Q
    let m := Q+A*j
    let w := succ r+binaryLength A
    let R := horizonRatio A (succ w) target
    let C := unit (cutoffExponent A R)
    let e := entryPrecision (succ w) C
    let c := p+num 552
    let K := realRootClock X floor p b m
    let q := scalarAt data.arithmetic.modulus x
    let d := scalarAt data.arithmetic.twist x
    let Z := harmonicSlope a S M L
    let u := nodeNumerator S Z (fact L) Q K₀ j
    let v := nodeDenominator S Z (fact L) Q K₀ j
    (Γ ⊢[PRAAx] scalarAt U x ≐ u) →
    (Γ ⊢[PRAAx] scalarAt V x ≐ v) →
    (Γ ⊢[PRAAx] le (S*R) (scalarAt data.horizon x)) →
    (Γ ⊢[PRAAx] le (scalarAt data.horizon x) (S*succ R)) →
    (Γ ⊢[PRAAx] le (scalarAt (lastCutoff data.grid data.horizon) x) C) →
    (Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*C) (scalarAt data.arithmetic.horizon x)) →
    (Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*pw two (two*(two*C)))
      (scalarAt data.arithmetic.horizon x)) →
    (Γ ⊢[PRAAx] le (coarseFloor A Q T (succ R) e) S) →
    (Γ ⊢[PRAAx] le (rootPrecision b C e) floor) →
    (Γ ⊢[PRAAx] le one q) →
    (Γ ⊢[PRAAx] Primes.prime d) → (Γ ⊢[PRAAx] par d ≐ one) → (Γ ⊢[PRAAx] gcd q d ≐ one) →
    (Γ ⊢[PRAAx] le (twistPhaseClock d e) c) →
    (Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q e)) c) →
    (Γ ⊢[PRAAx] distanceBounded (scaledPrime data x (radiusPoint (scalarAt U x) (scalarAt V x)))
      (qmul (radiusPoint b m) (qmul (radiusPoint b (b+m)) (observedMean q d c p K b m X))) one (unit r)) := by
  intro a S A X b m w R C e c K q d Z u v eU eV tail endH cap hLC hCheb coarse root hq hd ho hc hp ht
  let observation := primeObservation data
  let arithmetic := hData data
  let U' := scalarAt U x
  let V' := scalarAt V x
  let F := qmul (radiusPoint b (b+m)) (observedMean q d c p K b m X)
  let E := A*nodeGapCost A j
  have hX := active_cutoff_le_full (Γ := Γ) data.grid data.horizon x hS hN
  have near := literal_mesh_prime_against_finite observation U V arithmetic x Q j T M L K₀ p floor w target
    ha hS hN hQ hj hM hL hK₀ hX hCut hMesh mesh eU eV tail endH cap hLC hCheb coarse root hq hd ho hc hp ht
  have hb : Γ ⊢[PRAAx] le one b := positive_product _ _ (pw_one_le ha (num 3)) hQ
  have bound := observed_mean_bound q d c p K b m X C e hb (le_trans hX cap) hq hd ho hc hp ht
  have hF := factorial_positive (Γ := Γ) L
  have ratio := node_ratio S Z (fact L) Q K₀ j hS hF hQ
  have huv : Γ ⊢[PRAAx] lt U' V' := lt_congr eU.eqSymm eV.eqSymm ratio.andE₂.andE₁
  have hV : Γ ⊢[PRAAx] le one V' := le_congr (.eqRefl one) eV.eqSymm
    (le_trans ratio.andE₁ (le_of_lt ratio.andE₂.andE₁))
  have gap := node_gap_budget S Z (fact L) Q K₀ j hF hQ
  have gap' : Γ ⊢[PRAAx] le V' (succ S*monus V' U') :=
    le_congr eV.eqSymm (congrMul (.eqRefl _) (congrMonus eV.eqSymm eU.eqSymm)) gap
  have hY := inverse_mass_bound A S U' V' huv gap'
  have paid := coarse_floor_payments A Q j T (succ R) e S hj hQ coarse
  have actual := literal_inverse_mass_at_node a S Q M L K₀ j ha hS hQ hM hL hK₀ paid.andE₁
  have invEq : Γ ⊢[PRAAx] inverseMass A S U' V' ≐ inverseMass A S u v :=
    qmul_congr (.eqRefl _) (radius_congr eV (congrMonus eV eU))
  have inv := distance_congr invEq.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) actual
  have precision : Γ ⊢[PRAAx] le (succ r) (succ w) := le_trans (le_add_right _ _) (le_succ_self w)
  have cost : Γ ⊢[PRAAx] le ((C*observedCap C)*unit (succ r)) (unit e) :=
    le_trans (Common.mul_le_mul (mul_le_mul_left C (observed_cap_le_entry_error C))
      (pw_le_pw_exp Common.one_le_two precision)) (entry_precision_payment (succ w) C C (le_refl C))
  have inversePay : Γ ⊢[PRAAx] le (((C*observedCap C)*E)*unit (succ r)) S :=
    le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left E cost))
      paid.andE₂.andE₂.andE₂.andE₂
  exact scaled_prime_at_paid_rates data U V x F (radiusPoint b m) r (C*observedCap C) E hS hV huv
    bound hY near inv inversePay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalScaledMeshPrime

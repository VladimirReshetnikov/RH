import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalRateGap
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaLiteralBaseRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaExponentialRateBounds

/-! Obtain the step and apartness bounds with an independent fine
floor. The geometric budget uses S*Q, while Q still measures the
physical displacement. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaSharpPhysicalStep

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeMoment (harmonicSlope harmonic_slope_bounds)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (inverse_bound lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bounded_product_one_right qone reciprocal)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderNamedMeshClock (clock)
open PrimeRemainderRationalRateGap (multiplier_gap_against_cube scaled_multiplier)
open Products (fact)
open RationalHarmonicInterval (horizon)
open SignedGammaExponentialRateBounds (multiplier_bounds_of_cross)
open SignedGammaExponentialRateStep (fine_step_lower)
open SignedGammaLiteralBaseRows (meshRate)
open SignedGammaLiteralNodeClock (powerClock)
open SignedGammaNamedExponentialRate (cutoff cutoff_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For a cutoff below S*T, the required fine floor does not grow
with S. The two terms pay apartness and the growth estimate. -/
def fineFloor (a T : PTm n) : PTm n :=
  let M := pw a (num 3)
  (num 3*M*M)*(two*two)+T*(two*M)

/-- All rate comparisons concern the literal multiplier. At physical
step 1/Q the divided multiplier is bounded by 2*a³/S even though Q's
floor depends only on the cutoff-to-grid ratio. -/
theorem independent_step (S a Q N l L r H T : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (ha : Γ ⊢[PRAAx] le one a) (hQ : Γ ⊢[PRAAx] le one Q)
    (hL : Γ ⊢[PRAAx] le (horizon (succ S) S (mesh l)) L)
    (hH : Γ ⊢[PRAAx] le H (S*T)) (hFine : Γ ⊢[PRAAx] le (fineFloor a T) Q) :
    let M := pw a (num 3)
    let u := meshRate S a Q N l L r
    let B := S*Q
    let h := radiusPoint one Q
    Γ ⊢[PRAAx] bounded u one one ⋏ distanceBounded u qone (two*M) B ⋏
      lower (qsub u qone) one ((two*two)*B) ⋏ bounded (quotient (qsub u qone) h) (two*M) S ⋏
      le (H*(two*M)) B ⋏ GaussianNameReciprocal.lower h Q := by
  intro M u B h
  let C := num 3*M*M
  let F := fact L
  let Z := harmonicSlope a S (mesh l) L
  let A := S*Z
  let k := cutoff Z (clock S a Q N r+powerClock Z N r)
  let D := (two*two)*B
  have hM := pw_one_le ha (num 3)
  have hF := factorial_positive (Γ := Γ) L
  have hB := positive_product S Q hS hQ
  have h2 : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_succ one
  have h3 : Γ ⊢[PRAAx] le one (num 3 : PTm n) := Common.one_le_succ two
  have h4 := positive_product _ _ h2 h2
  have hMesh := GammaEulerConstantName.mesh_positive (Γ := Γ) (GaussianHarmonicLogarithmName.clock l)
  have hBlock : Γ ⊢[PRAAx] le (mesh l*succ S) L :=
    le_trans (mul_le_mul_left (mesh l) (le_add_right (succ S) S)) hL
  have hQB : Γ ⊢[PRAAx] le Q B :=
    le_congr (one_mul Q) (.eqRefl _) (mul_le_mul_right Q hS)
  have apartFloor : Γ ⊢[PRAAx] le (C*(two*two)) Q := le_trans (le_add_right _ _) hFine
  have bigEnough : Γ ⊢[PRAAx] le (C*(two*two)) B := le_trans apartFloor hQB
  have costPositive := positive_product _ _ (positive_product _ _ h3 hM) h4
  have small : Γ ⊢[PRAAx] le M B := le_trans
    (le_congr (Common.mul_one_right M)
      (by show Γ ⊢[PRAAx] M*(num 3*M*(two*two)) ≐ C*(two*two); dsimp [C]; ipra_ring)
      (mul_le_mul_left M costPositive)) bigEnough
  have hK := cutoff_positive (Γ := Γ) Z (clock S a Q N r+powerClock Z N r)
  have hSlope := harmonic_slope_bounds a S (mesh l) L hMesh hBlock
  have sTwo : Γ ⊢[PRAAx] le (succ S) (S*two) :=
    le_congr (succ_eq_add_one S).eqSymm (by ipra_ring) (add_le_add_left S hS)
  have lowerSlope : Γ ⊢[PRAAx] le F (A*two) :=
    le_trans (le_congr (one_mul F) (.eqRefl _) (mul_le_mul_right F hM))
      (le_trans hSlope.andE₁ (le_congr (.eqRefl _) (by dsimp [A]; ipra_ring) (mul_le_mul_right Z sTwo)))
  have hA := GaussianDominantScalarOrder.factor_positive_left A two (le_trans hF lowerSlope)
  have obs := multiplier_gap_against_cube a S Q (mesh l) L k hS hQ hMesh hBlock hK small
  have apart := multiplier_bounds_of_cross A F B M k two hA hF hB h2 lowerSlope hSlope.andE₂ hK bigEnough
  have rateEq : Γ ⊢[PRAAx] SignedGammaExponentialRateStep.multiplier A F B k ≐ u :=
    scaled_multiplier Z F S Q k hF hS hQ
  have lowerBefore : Γ ⊢[PRAAx] lower (qsub (SignedGammaExponentialRateStep.multiplier A F B k) qone) one D :=
    apart.andE₁
  have sep : Γ ⊢[PRAAx] lower (qsub u qone) one D := by
    ipra_eqSubst (lower (qsub (var 0) qone) one (Syn.shift D)) using rateEq, lowerBefore
  have stepFloor := fine_step_lower Q hQ
  have inv : Γ ⊢[PRAAx] bounded (reciprocal h) Q one := inverse_bound h one Q (le_refl one) hQ stepFloor
  have cross : Γ ⊢[PRAAx] le (((two*M)*Q)*S) ((two*M)*B) :=
    le_congr (.eqRefl _) (by unfold B; ipra_ring) (le_refl _)
  have rateBound : Γ ⊢[PRAAx] bounded (quotient (qsub u qone) h) (two*M) S :=
    bounded_radius_mono _ ((two*M)*Q) B (two*M) S hB hS cross
      (bounded_product_one_right hB obs.andE₂.andE₁ inv)
  have hT : Γ ⊢[PRAAx] le (T*(two*M)) Q := le_trans (le_add_left _ _) hFine
  have growth : Γ ⊢[PRAAx] le (H*(two*M)) B :=
    le_trans (mul_le_mul_right (two*M) hH) (le_congr (by ipra_ring) (.eqRefl B) (mul_le_mul_left S hT))
  exact .andI obs.andE₁ (.andI obs.andE₂.andE₁ (.andI sep (.andI rateBound (.andI growth stepFloor))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaSharpPhysicalStep

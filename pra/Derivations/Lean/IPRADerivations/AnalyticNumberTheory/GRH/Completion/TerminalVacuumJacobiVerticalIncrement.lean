import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiVerticalArguments
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiVerticalProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHorizontalSlope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorPanelSchedule

/-! The actual vertical quotient at one signed mode. Both coordinate
steps use the same native exponential and CM coefficient snapshots. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiVerticalIncrement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerDecayAddition (decay_point_bounded)
open GaussianEulerDecayMesh (observation)
open GaussianExponentialReference (unit_monotone)
open GaussianFourierPhasePoint (point_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bounded_negative bounded_product)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiComplexSlope (verticalSlope)
open TerminalVacuumJacobiGaugeCoordinates (radialSquare holomorphicIndex)
open TerminalVacuumJacobiGaugeSamples (holomorphicSample rotation denominator_positive)
open TerminalVacuumJacobiHorizontalSlope (quotient_bound)
open TerminalVacuumJacobiPhaseLinear (angleNumerator angleDenominator)
open TerminalVacuumJacobiSignedPhaseLinear (signed)
open TerminalVacuumJacobiSummand (halfIndex phaseOrder order_positive)
open TerminalVacuumJacobiVerticalArguments (radialLinear radial_factor argument_eq)
open TerminalVacuumJacobiVerticalPhase (linear phaseCap budgetAt phase_step)
open TerminalVacuumJacobiVerticalProduct (product_step)
open TerminalVacuumJacobiVerticalRadial (lowerTime radial_step_weighted)
open TwistThetaDetectorPanelSchedule (pi_sample_upper)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def extent (d : PTm n) := two*d+two

def observationBudget (R S : PTm n) := phaseCap*(num 4*R+num 20*S)+two*R*budgetAt zero

/-- Express the actual radial remainder over the physical step denominator. -/
theorem radial_rebase (W W' r q t N s D G R S : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] le one S)
    (rate : Γ ⊢[PRAAx] le (s*N) (G*D)) (clock : Γ ⊢[PRAAx] le t q)
    (raw : Γ ⊢[PRAAx] distanceBounded W' (qmul W (qadd qone r))
      (R*(num 3*(s*s)*unit q+num 4*(D*D))+S*(num 20*(D*D))) (S*((D*D)*unit q))) :
    Γ ⊢[PRAAx] distanceBounded W' (qmul W (qadd qone r))
      (num 3*R*(G*G)*unit t+(num 4*R+num 20*S)*(N*N)) (S*((N*N)*unit t)) := by
  let V := unit q
  let U := unit t
  have hU := Common.one_le_mul _ _ hS (Common.one_le_mul _ _ (Common.one_le_mul _ _ hN hN) (unit_positive t))
  have hV := Common.one_le_mul _ _ hS (Common.one_le_mul _ _ (Common.one_le_mul _ _ hD hD) (unit_positive q))
  have sq := Common.mul_le_mul rate rate
  have paid : Γ ⊢[PRAAx] le
      ((R*(num 3*(s*s)*V+num 4*(D*D))+S*(num 20*(D*D)))*(S*((N*N)*U)))
      ((num 3*R*(G*G)*U+(num 4*R+num 20*S)*(N*N))*(S*((D*D)*V))) := by
    ipra_le 3*𝔞 R*𝔞 S*𝔞 U*𝔞 V*sl sq+
      (4*𝔞 R+20*𝔞 S)*𝔞 S*(𝔞 N)^2*(𝔞 D)^2*sl (unit_monotone clock)
  exact distance_radius_mono _ _ _ _ _ _ hV hU paid raw

theorem radial_rate (negative : Bool) (q t N c H f u D G R S : PTm n) (b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] le one S)
    (small : Γ ⊢[PRAAx] le (TerminalVacuumJacobiVerticalRadial.step N c f u) D)
    (rate : Γ ⊢[PRAAx] le (TerminalVacuumJacobiVerticalRadial.step N c f u*N) (G*D))
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+ZT.ofNat u)) H)
    (index : Γ ⊢[PRAAx] ZT.eq (halfIndex i) (signed negative f))
    (clock : Γ ⊢[PRAAx] le t q)
    (weight : Γ ⊢[PRAAx] bounded (observation (lowerTime negative N c H u b i) D q) R S) :
    let W := observation (c*radialSquare N H b i) D q
    let W' := observation (c*radialSquare N H (b+ZT.ofNat u) i) D q
    Γ ⊢[PRAAx] distanceBounded W' (qmul W (qadd qone (radialLinear negative N c f u D)))
      (num 3*R*(G*G)*unit t+(num 4*R+num 20*S)*(N*N)) (S*((N*N)*unit t)) := by
  intro W W'
  let s := TerminalVacuumJacobiVerticalRadial.step N c f u
  have raw := radial_step_weighted negative q N c H f u D R S b i hD small early late index hS weight
  rw [← radial_factor] at raw
  exact radial_rebase W W' (radialLinear negative N c f u D) q t N s D G R S hN hD hS rate clock raw

/-- Put the phase error at the common physical-step denominator. -/
theorem phase_rebase (P P' v h N g G t : PTm n)
    (hN : Γ ⊢[PRAAx] le one N)
    (rate : Γ ⊢[PRAAx] le (angleNumerator h g*N) (G*angleDenominator h (phaseOrder N)))
    (raw : let A := angleNumerator h g
           let B := angleDenominator h (phaseOrder N)
           Γ ⊢[PRAAx] distanceBounded P' (qmul P (qadd qone v))
             (phaseCap*(A*A)*unit t+budgetAt zero*(B*B)) ((B*B)*unit t)) :
    Γ ⊢[PRAAx] distanceBounded P' (qmul P (qadd qone v))
      (phaseCap*(G*G)*unit t+budgetAt zero*(N*N)) ((N*N)*unit t) := by
  let A := angleNumerator h g
  let B := angleDenominator h (phaseOrder N)
  let U := unit t
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ (order_positive N hN) (pi_guard h).andE₁
  have hBU := Common.one_le_mul _ _ (Common.one_le_mul _ _ hB hB) (unit_positive t)
  have hNU := Common.one_le_mul _ _ (Common.one_le_mul _ _ hN hN) (unit_positive t)
  have sq := Common.mul_le_mul rate rate
  have paid : Γ ⊢[PRAAx] le ((phaseCap*(A*A)*U+budgetAt zero*(B*B))*((N*N)*U))
      ((phaseCap*(G*G)*U+budgetAt zero*(N*N))*((B*B)*U)) := by
    ipra_le 𝔞(phaseCap : PTm n)*(𝔞 U)^2*sl sq
  exact distance_radius_mono _ _ _ _ _ _ hBU hNU paid raw

private theorem phase_rate (negative : Bool) (p t h N f u G : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (small : Γ ⊢[PRAAx] le (num 4*f*u) N)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (index : Γ ⊢[PRAAx] ZT.eq (halfIndex i) (signed negative f))
    (rate : Γ ⊢[PRAAx] le (angleNumerator h (TerminalVacuumJacobiVerticalPhase.step N f u)*N)
      (G*angleDenominator h (phaseOrder N))) :
    let P := rotation p N (holomorphicIndex N a b i)
    let P' := rotation p N (holomorphicIndex N a (b+ZT.ofNat u) i)
    Γ ⊢[PRAAx] distanceBounded P' (qmul P (qadd qone (linear negative h N f u)))
      (phaseCap*(G*G)*unit t+budgetAt zero*(N*N)) ((N*N)*unit t) := by
  intro P P'
  exact phase_rebase P P' (linear negative h N f u) h N (TerminalVacuumJacobiVerticalPhase.step N f u) G t hN rate
    (phase_step negative p t h N f u zero a b i hN small hp hh index)

theorem radial_norm (negative : Bool) (N c f u D G : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (rate : Γ ⊢[PRAAx] le (TerminalVacuumJacobiVerticalRadial.step N c f u*N) (G*D)) :
    Γ ⊢[PRAAx] bounded (radialLinear negative N c f u D) G N := by
  let s := TerminalVacuumJacobiVerticalRadial.step N c f u
  have base := bounded_radius_mono _ s D G N hD hN rate (decay_point_bounded s D hD)
  cases negative
  · exact base
  · exact bounded_negative _ _ _ hN base

/-- The vertical Taylor error is bounded by the actual radial
magnitude times the squared signed step, plus a dyadic observation
charge. Either endpoint can be used for the smaller Gaussian time. -/
theorem vertical_quotient (negative : Bool) (p q N d h H t f u R S : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hu : Γ ⊢[PRAAx] le one u) (hS : Γ ⊢[PRAAx] le one S)
    (small : Γ ⊢[PRAAx] le (extent d*f*u) N)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+ZT.ofNat u)) H)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (clock : Γ ⊢[PRAAx] le t q)
    (index : Γ ⊢[PRAAx] ZT.eq (halfIndex i) (signed negative f))
    (radial : let c := numerator d h
              let D := TerminalVacuumJacobiGaugeSamples.denominator N (denominator h)
              Γ ⊢[PRAAx] bounded (observation (c*radialSquare N H b i) D q) R S ⋏
                  bounded (observation (lowerTime negative N c H u b i) D q) R S) :
    let c := numerator d h
    let e := denominator h
    let G := extent d*f*u
    let X := holomorphicSample p q N c e H a b i
    let Y := holomorphicSample p q N c e H a (b+ZT.ofNat u) i
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint N u) (qsub Y X))
      (qmul X (verticalSlope d h (signed negative f)))
      (N*(num 6*R*phaseCap*(G*G)*unit t+observationBudget R S*(N*N))) (u*(S*((N*N)*unit t))) := by
  intro c e G X Y
  let s := TerminalVacuumJacobiVerticalRadial.step N c f u
  let A := angleNumerator h (TerminalVacuumJacobiVerticalPhase.step N f u)
  let B := angleDenominator h (phaseOrder N)
  let D := TerminalVacuumJacobiGaugeSamples.denominator N e
  let r := radialLinear negative N c f u D
  let v := linear negative h N f u
  let L := (N*N)*unit t
  let W := observation (c*radialSquare N H b i) D q
  let W' := observation (c*radialSquare N H (b+ZT.ofNat u) i) D q
  let P := rotation p N (holomorphicIndex N a b i)
  let P' := rotation p N (holomorphicIndex N a (b+ZT.ofNat u) i)
  change Γ ⊢[PRAAx] le G N at small
  have coeff := coefficient_range d h hd
  have hD := denominator_positive N e hN coeff.andE₁
  have hO := order_positive N hN
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ hO (pi_guard h).andE₁
  have hL := Common.one_le_mul _ _ (Common.one_le_mul _ _ hN hN) (unit_positive t)
  have hSL := Common.one_le_mul _ _ hS hL
  have radialBound : Γ ⊢[PRAAx] le (s*N) (G*D) := by
    have cap := coeff.andE₂.andE₂
    unfold s G D c e extent TerminalVacuumJacobiVerticalRadial.step TerminalVacuumJacobiGaugeSamples.denominator
    ipra_le 4*(𝔞 N)^2*𝔞 f*𝔞 u*sl cap+8*𝔞(denominator h)*(𝔞 N)^2*𝔞 f*𝔞 u
  have phaseBound : Γ ⊢[PRAAx] le (A*N) (G*B) := by
    have cap := pi_sample_upper (Γ := Γ) h
    unfold A G B extent angleNumerator angleDenominator phaseOrder TerminalVacuumJacobiVerticalPhase.step
    ipra_le 8*(𝔞 N)^2*𝔞 f*𝔞 u*sl cap+32*𝔞 d*𝔞(piDenominator h)*(𝔞 N)^2*𝔞 f*𝔞 u
  have localRadial : Γ ⊢[PRAAx] le s D := by
    apply mul_le_cancel_at (Common.pos_of_one_le hN)
    ipra_le sl radialBound+𝔞 D*sl small
  have localPhase : Γ ⊢[PRAAx] le (num 4*f*u) N := by
    have cost := small
    unfold G extent at cost
    ipra_le sl cost+2*𝔞 f*𝔞 u*sl hd+8*𝔞 f*𝔞 u
  have rad := radial_rate negative q t N c H f u D G R S b i hN hD hS localRadial radialBound
    early late index clock radial.andE₂
  have ph := phase_rate negative p t h N f u G a b i hN localPhase hp hh index phaseBound
  have rNorm := radial_norm negative N c f u D G hN hD radialBound
  have vNorm : Γ ⊢[PRAAx] bounded v G N :=
    point_bound negative A B G N hB hN (le_congr (mul_comm A N) (.eqRefl _) phaseBound)
  have rUnit := bounded_radius_mono r G N one one hN (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm small) rNorm
  have mixed := bounded_radius_mono _ (G*G) (N*N) ((G*G)*unit t) L (Common.one_le_mul _ _ hN hN) hL
    (le_congr (by unfold L; ipra_ring) (.eqRefl _) (le_refl _))
    (bounded_product r v G N G N hN hN rNorm vNorm)
  have phaseNorm (w : ZT n) : Γ ⊢[PRAAx] bounded (rotation p N w) phaseCap one :=
    root_sample_bounded p (phaseOrder N) _ hO (le_of_lt (remainder_range _ _ hO))
  have product := product_step W W' P P' r v R S phaseCap _ _ _ L hS hL radial.andE₁
    (phaseNorm _) (phaseNorm _) rUnit mixed rad ph
  apply quotient_bound X Y (verticalSlope d h (signed negative f)) N u _ _ hN hu hSL
  exact distance_congr (.eqRefl Y)
    (qmul_congr (.eqRefl X) (qadd_congr (.eqRefl _) (argument_eq negative d h N f u hN)))
    (by unfold observationBudget; ipra_ring) (.eqRefl _) product

#print axioms vertical_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiVerticalIncrement

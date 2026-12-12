import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSignedArguments
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiVerticalIncrement

/-! A signed lattice step has a complex linear approximation at the
actual native Gaussian and phase observations, with independent signs
for both changes. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedIncrement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder_range)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEulerDecayMesh (observation)
open GaussianFourierPhasePoint (point_bound)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul qadd qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product bound_congr)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiGaugeCoordinates (radialSquare holomorphicIndex)
open TerminalVacuumJacobiGaugeSamples (holomorphicSample rotation denominator_positive)
open TerminalVacuumJacobiNativeSlope (signedSlope sign_cases)
open TerminalVacuumJacobiPhaseLinear (angleNumerator angleDenominator)
open TerminalVacuumJacobiSignedPhaseLinear (signed)
open TerminalVacuumJacobiSummand (halfIndex phaseOrder order_positive)
open TerminalVacuumJacobiSignedGeometry (realCoordinate size displacement phase_change radial_change)
open TerminalVacuumJacobiSignedArguments (argument_eq)
open TerminalVacuumJacobiVerticalArguments (radialLinear radial_factor)
open TerminalVacuumJacobiVerticalIncrement (extent observationBudget radial_rebase phase_rebase radial_norm)
open TerminalVacuumJacobiVerticalPhase (linear phaseCap rotation_step)
open TerminalVacuumJacobiVerticalProduct (product_step)
open TerminalVacuumJacobiVerticalRadial (stepFactor minTime radial_step_of_change)
open TwistThetaDetectorPanelSchedule (pi_sample_upper)
open TwistThetaGaussianSchedule (piDenominator pi_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem subtract_increment (X Y D : PTm n) :
    Γ ⊢[PRAAx] qsub Y (qadd X D) ≐ qsub (qsub Y X) D := by
  ipra_gauss_eq

private theorem signed_at (phaseNegative radialNegative : Bool)
    (p q N d h H t R S : PTm n) (a b u v i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hS : Γ ⊢[PRAAx] le one S)
    (small : Γ ⊢[PRAAx] le (extent d*zabs (halfIndex i)*size u v) N)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+v)) H)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (clock : Γ ⊢[PRAAx] le t q)
    (phaseSign : Γ ⊢[PRAAx] ZT.eq (halfIndex i*realCoordinate u v)
      (signed phaseNegative (zabs (halfIndex i*realCoordinate u v))))
    (radialSign : Γ ⊢[PRAAx] ZT.eq (halfIndex i*v) (signed radialNegative (zabs (halfIndex i*v))))
    (radial : let c := numerator d h
              let D := TerminalVacuumJacobiGaugeSamples.denominator N (denominator h)
              Γ ⊢[PRAAx] bounded (observation (c*radialSquare N H b i) D q) R S ⋏
                  bounded (observation (c*radialSquare N H (b+v) i) D q) R S) :
    let c := numerator d h
    let e := denominator h
    let G := extent d*zabs (halfIndex i)*size u v
    let X := holomorphicSample p q N c e H a b i
    let Y := holomorphicSample p q N c e H (a+u) (b+v) i
    Γ ⊢[PRAAx] distanceBounded (qsub Y X)
      (qmul (displacement d h N u v) (qmul X (signedSlope h (halfIndex i))))
      (num 6*R*phaseCap*(G*G)*unit t+observationBudget R S*(N*N)) (S*((N*N)*unit t)) := by
  intro c e G X Y
  let F := halfIndex i
  let f := zabs F
  let m := size u v
  let gP := zabs (F*realCoordinate u v)
  let gV := zabs (F*v)
  let s := TerminalVacuumJacobiVerticalRadial.step N c one gV
  let g := TerminalVacuumJacobiVerticalPhase.step N one gP
  let A := angleNumerator h g
  let B := angleDenominator h (phaseOrder N)
  let D := TerminalVacuumJacobiGaugeSamples.denominator N e
  let r := radialLinear radialNegative N c one gV D
  let w := linear phaseNegative h N one gP
  let L := (N*N)*unit t
  let W := observation (c*radialSquare N H b i) D q
  let W' := observation (c*radialSquare N H (b+v) i) D q
  let P := rotation p N (holomorphicIndex N a b i)
  let P' := rotation p N (holomorphicIndex N (a+u) (b+v) i)
  have absP : Γ ⊢[PRAAx] gP ≐ f*zabs (realCoordinate u v) := LeanProofs.IPRA.Foundations.GapDecision.zabs_mul _ _
  have absV : Γ ⊢[PRAAx] gV ≐ f*zabs v := LeanProofs.IPRA.Foundations.GapDecision.zabs_mul _ _
  have fitP : Γ ⊢[PRAAx] le gP (f*m) :=
    le_congr absP.eqSymm (.eqRefl _) (mul_le_mul_left f (le_add_right _ _))
  have fitV : Γ ⊢[PRAAx] le gV (f*m) :=
    le_congr absV.eqSymm (.eqRefl _) (mul_le_mul_left f (le_add_left _ _))
  change Γ ⊢[PRAAx] le (extent d*f*m) N at small
  have coeff := coefficient_range d h hd
  have hD := denominator_positive N e hN coeff.andE₁
  have hO := order_positive N hN
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ hO (pi_guard h).andE₁
  have hL := Common.one_le_mul _ _ (Common.one_le_mul _ _ hN hN) (unit_positive t)
  have radialBound : Γ ⊢[PRAAx] le (s*N) (G*D) := by
    have cap := coeff.andE₂.andE₂
    change Γ ⊢[PRAAx] le (s*N) ((extent d*f*m)*D)
    unfold s D c e extent TerminalVacuumJacobiVerticalRadial.step TerminalVacuumJacobiGaugeSamples.denominator
    ipra_le 4*(𝔞 N)^2*𝔞 gV*sl cap+
      8*𝔞 d*𝔞(denominator h)*(𝔞 N)^2*sl fitV+8*𝔞(denominator h)*(𝔞 N)^2*𝔞 f*𝔞 m
  have phaseBound : Γ ⊢[PRAAx] le (A*N) (G*B) := by
    have cap := pi_sample_upper (Γ := Γ) h
    change Γ ⊢[PRAAx] le (A*N) ((extent d*f*m)*B)
    unfold A g B extent angleNumerator angleDenominator phaseOrder TerminalVacuumJacobiVerticalPhase.step
    ipra_le 8*(𝔞 N)^2*𝔞 gP*sl cap+
      32*𝔞(piDenominator h)*(𝔞 N)^2*(sl fitP+𝔞 d*𝔞 f*𝔞 m)
  have localRadial : Γ ⊢[PRAAx] le s D := by
    have small' : Γ ⊢[PRAAx] le G N := small
    apply mul_le_cancel_at (Common.pos_of_one_le hN)
    ipra_le sl radialBound+𝔞 D*sl small'
  have localPhase : Γ ⊢[PRAAx] le (num 8*g) (phaseOrder N) := by
    unfold extent at small
    unfold g phaseOrder TerminalVacuumJacobiVerticalPhase.step
    ipra_le 16*𝔞 N*sl small+32*𝔞 N*(sl fitP+𝔞 d*𝔞 f*𝔞 m)
  let A₀ := c*radialSquare N H b i
  let A₁ := c*radialSquare N H (b+v) i
  have smaller : Γ ⊢[PRAAx] bounded (observation (minTime radialNegative A₀ A₁) D q) R S := by
    cases radialNegative
    · exact radial.andE₁
    · exact radial.andE₂
  have radialRaw := radial_step_of_change radialNegative q A₀ A₁ s D R S hD localRadial
    (radial_change radialNegative N c H gV b v i early late radialSign) hS smaller
  have eq := radial_factor radialNegative N c one gV D
  change qadd qone r = stepFactor radialNegative s D at eq
  rw [← eq] at radialRaw
  have rad := radial_rebase W W' r q t N s D G R S hN hD hS radialBound clock radialRaw
  have ph := phase_rebase P P' w h N g G t hN phaseBound
    (rotation_step phaseNegative p t h N g zero _ _ hN localPhase hp hh
      (phase_change phaseNegative N gP a b u v i phaseSign))
  have rNorm := radial_norm radialNegative N c one gV D G hN hD radialBound
  have wNorm : Γ ⊢[PRAAx] bounded w G N :=
    point_bound phaseNegative A B G N hB hN (le_congr (mul_comm A N) (.eqRefl _) phaseBound)
  have small' : Γ ⊢[PRAAx] le G N := small
  have rUnit := bounded_radius_mono r G N one one hN (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm small') rNorm
  have mixed := bounded_radius_mono _ (G*G) (N*N) ((G*G)*unit t) L (Common.one_le_mul _ _ hN hN) hL
    (le_congr (by unfold L; ipra_ring) (.eqRefl _) (le_refl _))
    (bounded_product r w G N G N hN hN rNorm wNorm)
  have phaseNorm (k : ZT n) : Γ ⊢[PRAAx] bounded (rotation p N k) phaseCap one :=
    root_sample_bounded p (phaseOrder N) _ hO (le_of_lt (remainder_range _ _ hO))
  have product := product_step W W' P P' r w R S phaseCap _ _ _ L hS hL radial.andE₁
    (phaseNorm _) (phaseNorm _) rUnit mixed rad ph
  let Z := displacement d h N u v
  let V := signedSlope h F
  let target := qmul Z (qmul X V)
  have order : Γ ⊢[PRAAx] qmul X (qmul Z V) ≐ target :=
    (qmul_associative X Z V).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative X Z) (.eqRefl V)).eqTrans (qmul_associative Z X V))
  have linearized : Γ ⊢[PRAAx] qmul X (qadd qone (qadd r w)) ≐ qadd X target :=
    (qmul_add X qone (qadd r w)).eqTrans
      (qadd_congr (qmul_one_right X (qmul_canonical _ _))
        ((qmul_congr (.eqRefl X) (argument_eq phaseNegative radialNegative d h N gP gV F u v hN phaseSign radialSign)).eqTrans order))
  exact bound_congr (subtract_increment X Y target) (.eqRefl _) (.eqRefl _)
    (distance_congr (.eqRefl Y) linearized (by unfold observationBudget; ipra_ring) (.eqRefl _) product)

/-- Uniform quadratic error at a fixed native mode, regardless of the
signs of the two lattice coordinates. -/
theorem signed_increment (p q N d h H t R S : PTm n) (a b u v i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hS : Γ ⊢[PRAAx] le one S)
    (small : Γ ⊢[PRAAx] le (extent d*zabs (halfIndex i)*size u v) N)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+v)) H)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (clock : Γ ⊢[PRAAx] le t q)
    (radial : let c := numerator d h
              let D := TerminalVacuumJacobiGaugeSamples.denominator N (denominator h)
              Γ ⊢[PRAAx] bounded (observation (c*radialSquare N H b i) D q) R S ⋏
                  bounded (observation (c*radialSquare N H (b+v) i) D q) R S) :
    let c := numerator d h
    let e := denominator h
    let G := extent d*zabs (halfIndex i)*size u v
    let X := holomorphicSample p q N c e H a b i
    let Y := holomorphicSample p q N c e H (a+u) (b+v) i
    Γ ⊢[PRAAx] distanceBounded (qsub Y X)
      (qmul (displacement d h N u v) (qmul X (signedSlope h (halfIndex i))))
      (num 6*R*phaseCap*(G*G)*unit t+observationBudget R S*(N*N)) (S*((N*N)*unit t)) := by
  intro c e G X Y
  refine .orE (sign_cases (halfIndex i*realCoordinate u v)) ?_ ?_
  · have sign := Prf.hyp0 (Γ := Γ) (Ax := PRAAx) (φ := ZT.eq (halfIndex i*realCoordinate u v)
      (signed false (zabs (halfIndex i*realCoordinate u v))))
    exact .orE (sign_cases (halfIndex i*v))
      (signed_at false false p q N d h H t R S a b u v i hN.wk.wk hd.wk.wk hS.wk.wk
        small.wk.wk early.wk.wk late.wk.wk hp.wk.wk hh.wk.wk clock.wk.wk sign.wk Prf.hyp0 radial.wk.wk)
      (signed_at false true p q N d h H t R S a b u v i hN.wk.wk hd.wk.wk hS.wk.wk
        small.wk.wk early.wk.wk late.wk.wk hp.wk.wk hh.wk.wk clock.wk.wk sign.wk Prf.hyp0 radial.wk.wk)
  · have sign := Prf.hyp0 (Γ := Γ) (Ax := PRAAx) (φ := ZT.eq (halfIndex i*realCoordinate u v)
      (signed true (zabs (halfIndex i*realCoordinate u v))))
    exact .orE (sign_cases (halfIndex i*v))
      (signed_at true false p q N d h H t R S a b u v i hN.wk.wk hd.wk.wk hS.wk.wk
        small.wk.wk early.wk.wk late.wk.wk hp.wk.wk hh.wk.wk clock.wk.wk sign.wk Prf.hyp0 radial.wk.wk)
      (signed_at true true p q N d h H t R S a b u v i hN.wk.wk hd.wk.wk hS.wk.wk
        small.wk.wk early.wk.wk late.wk.wk hp.wk.wk hh.wk.wk clock.wk.wk sign.wk Prf.hyp0 radial.wk.wk)

#print axioms signed_increment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedIncrement

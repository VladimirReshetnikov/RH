import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiVerticalIncrement

/-! A joint lattice step has a complex linear approximation at the
actual native Gaussian and phase observations. The Taylor remainder
retains the Gaussian norm and the mixed radial-phase term. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiComplexIncrement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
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
open TerminalVacuumJacobiNativeSlope (signedSlope)
open TerminalVacuumJacobiPhaseLinear (angleNumerator angleDenominator)
open TerminalVacuumJacobiSignedPhaseLinear (signed)
open TerminalVacuumJacobiSummand (halfIndex phaseOrder order_positive)
open TerminalVacuumJacobiVerticalArguments (radialLinear displacement argument_eq_at)
open TerminalVacuumJacobiVerticalIncrement (extent observationBudget radial_rate phase_rebase radial_norm)
open TerminalVacuumJacobiVerticalPhase (linear phaseCap phase_step_at)
open TerminalVacuumJacobiVerticalProduct (product_step)
open TerminalVacuumJacobiVerticalRadial (lowerTime)
open TwistThetaDetectorPanelSchedule (pi_sample_upper)
open TwistThetaGaussianSchedule (piDenominator pi_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem subtract_increment (X Y D : PTm n) :
    Γ ⊢[PRAAx] qsub Y (qadd X D) ≐ qsub (qsub Y X) D := by
  ipra_gauss_eq

/-- A simultaneous nonnegative step in both lattice coordinates has
one complex derivative coefficient at the same native CM snapshot. -/
theorem complex_increment (negative : Bool) (p q N d h H t f u v R S : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hS : Γ ⊢[PRAAx] le one S)
    (small : Γ ⊢[PRAAx] le (extent d*f*(u+v)) N)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+ZT.ofNat v)) H)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (clock : Γ ⊢[PRAAx] le t q)
    (index : Γ ⊢[PRAAx] ZT.eq (halfIndex i) (signed negative f))
    (radial : let c := numerator d h
              let D := TerminalVacuumJacobiGaugeSamples.denominator N (denominator h)
              Γ ⊢[PRAAx] bounded (observation (c*radialSquare N H b i) D q) R S ⋏
                  bounded (observation (lowerTime negative N c H v b i) D q) R S) :
    let c := numerator d h
    let e := denominator h
    let G := extent d*f*(u+v)
    let X := holomorphicSample p q N c e H a b i
    let Y := holomorphicSample p q N c e H (a+ZT.ofNat u) (b+ZT.ofNat v) i
    Γ ⊢[PRAAx] distanceBounded (qsub Y X)
      (qmul (displacement d h N u v) (qmul X (signedSlope h (signed negative f))))
      (num 6*R*phaseCap*(G*G)*unit t+observationBudget R S*(N*N)) (S*((N*N)*unit t)) := by
  intro c e G X Y
  let s := TerminalVacuumJacobiVerticalRadial.step N c f v
  let g := TerminalVacuumJacobiVerticalPhase.step N f (two*u+v)
  let A := angleNumerator h g
  let B := angleDenominator h (phaseOrder N)
  let D := TerminalVacuumJacobiGaugeSamples.denominator N e
  let r := radialLinear negative N c f v D
  let w := linear negative h N f (two*u+v)
  let L := (N*N)*unit t
  let W := observation (c*radialSquare N H b i) D q
  let W' := observation (c*radialSquare N H (b+ZT.ofNat v) i) D q
  let P := rotation p N (holomorphicIndex N a b i)
  let P' := rotation p N (holomorphicIndex N (a+ZT.ofNat u) (b+ZT.ofNat v) i)
  change Γ ⊢[PRAAx] le G N at small
  have coeff := coefficient_range d h hd
  have hD := denominator_positive N e hN coeff.andE₁
  have hO := order_positive N hN
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ hO (pi_guard h).andE₁
  have hL := Common.one_le_mul _ _ (Common.one_le_mul _ _ hN hN) (unit_positive t)
  have radialBound : Γ ⊢[PRAAx] le (s*N) (G*D) := by
    have cap := coeff.andE₂.andE₂
    unfold s G D c e extent TerminalVacuumJacobiVerticalRadial.step TerminalVacuumJacobiGaugeSamples.denominator
    ipra_le 4*(𝔞 N)^2*𝔞 f*𝔞 v*sl cap+
      8*𝔞(denominator h)*(𝔞 N)^2*𝔞 f*(𝔞 d*𝔞 u+𝔞 u+𝔞 v)
  have phaseBound : Γ ⊢[PRAAx] le (A*N) (G*B) := by
    have cap := pi_sample_upper (Γ := Γ) h
    unfold A g G B extent angleNumerator angleDenominator phaseOrder TerminalVacuumJacobiVerticalPhase.step
    ipra_le 8*(𝔞 N)^2*𝔞 f*(2*𝔞 u+𝔞 v)*sl cap+
      32*𝔞(piDenominator h)*(𝔞 N)^2*𝔞 f*((𝔞 u+𝔞 v)*sl hd+4*𝔞 u+5*𝔞 v)
  have localRadial : Γ ⊢[PRAAx] le s D := by
    apply mul_le_cancel_at (Common.pos_of_one_le hN)
    ipra_le sl radialBound+𝔞 D*sl small
  have localPhase : Γ ⊢[PRAAx] le (num 8*g) (phaseOrder N) := by
    have cost := small
    unfold G extent at cost
    unfold g phaseOrder TerminalVacuumJacobiVerticalPhase.step
    ipra_le 16*𝔞 N*sl cost+32*𝔞 N*𝔞 f*((𝔞 u+𝔞 v)*sl hd+4*𝔞 u+5*𝔞 v)
  have rad := radial_rate negative q t N c H f v D G R S b i hN hD hS localRadial radialBound
    early late index clock radial.andE₂
  have ph := phase_rebase P P' w h N g G t hN phaseBound
    (phase_step_at negative p t h N f u v zero a b i hN localPhase hp hh index)
  have rNorm := radial_norm negative N c f v D G hN hD radialBound
  have wNorm : Γ ⊢[PRAAx] bounded w G N :=
    point_bound negative A B G N hB hN (le_congr (mul_comm A N) (.eqRefl _) phaseBound)
  have rUnit := bounded_radius_mono r G N one one hN (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm small) rNorm
  have mixed := bounded_radius_mono _ (G*G) (N*N) ((G*G)*unit t) L (Common.one_le_mul _ _ hN hN) hL
    (le_congr (by unfold L; ipra_ring) (.eqRefl _) (le_refl _))
    (bounded_product r w G N G N hN hN rNorm wNorm)
  have phaseNorm (k : ZT n) : Γ ⊢[PRAAx] bounded (rotation p N k) phaseCap one :=
    root_sample_bounded p (phaseOrder N) _ hO (le_of_lt (remainder_range _ _ hO))
  have product := product_step W W' P P' r w R S phaseCap _ _ _ L hS hL radial.andE₁
    (phaseNorm _) (phaseNorm _) rUnit mixed rad ph
  let Z := displacement d h N u v
  let V := signedSlope h (signed negative f)
  let target := qmul Z (qmul X V)
  have order : Γ ⊢[PRAAx] qmul X (qmul Z V) ≐ target :=
    (qmul_associative X Z V).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative X Z) (.eqRefl V)).eqTrans (qmul_associative Z X V))
  have linearized : Γ ⊢[PRAAx] qmul X (qadd qone (qadd r w)) ≐ qadd X target :=
    (qmul_add X qone (qadd r w)).eqTrans
      (qadd_congr (qmul_one_right X (qmul_canonical _ _))
        ((qmul_congr (.eqRefl X) (argument_eq_at negative d h N f u v hN)).eqTrans order))
  exact bound_congr (subtract_increment X Y target) (.eqRefl _) (.eqRefl _)
    (distance_congr (.eqRefl Y) linearized (by unfold observationBudget; ipra_ring) (.eqRefl _) product)

#print axioms complex_increment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiComplexIncrement

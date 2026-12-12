import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHorizontalSlope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSignedPhaseLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHolomorphicIncrement

/-! A horizontal difference quotient of the literal damped Jacobi row
has its Fourier derivative at the original pi coefficient. Separate
denominators retain the second-frequency norm in the quadratic error. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHorizontalIncrement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianEulerDecayMesh (observation)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_common_factor)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TerminalVacuumJacobiGaugeCoordinates (base holomorphicIndex radialSquare)
open TerminalVacuumJacobiGaugeSamples (denominator denominator_positive holomorphicSample)
open TerminalVacuumJacobiHolomorphicIncrement (phase_increment)
open TerminalVacuumJacobiHorizontalSlope (phaseStep slope small_phase_step linear_argument quotient_bound)
open TerminalVacuumJacobiPhaseLinear (angleNumerator angleDenominator)
open TerminalVacuumJacobiSignedPhaseLinear (signed budget signed_step)
open TerminalVacuumJacobiSummand (halfIndex phaseOrder order_positive)
open TerminalVacuumSignedPhaseAdd (phase_product)
open TerminalVacuumSignedPhaseMod (phase_congr)
open TwistThetaGaussianSchedule (pi_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def additionBudget : PTm n := two*TerminalVacuumSignedPhaseAdd.budget

private theorem index_add (negative : Bool) (N f u : PTm n) (a b i : ZT n)
    (hf : Γ ⊢[PRAAx] ZT.eq (halfIndex i) (signed negative f)) :
    Γ ⊢[PRAAx] ZT.eq
      (signed negative (phaseStep N f u)+holomorphicIndex N a b i-holomorphicIndex N (a+ZT.ofNat u) b i)
      (ZT.ofNat (phaseOrder N)*ZT.ofNat zero) := by
  have e := ZT.toZ_eq hf
  apply ZT.derive
  cases negative <;>
    simp only [holomorphicIndex,base,phaseStep,signed,Bool.false_eq_true,if_false,if_true,
      ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat] at e ⊢ <;>
    ipra_simps <;> linear_combination -(8*𝔞 N*𝔞 u)*e

private theorem phase_translate (negative : Bool) (p q N c e H t f u : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hf : Γ ⊢[PRAAx] ZT.eq (halfIndex i) (signed negative f)) :
    let Y := holomorphicSample p q N c e H (a+ZT.ofNat u) b i
    let X := holomorphicSample p q N c e H a b i
    let factor := rootSample p (phaseOrder N) (remainder (signed negative (phaseStep N f u)) (phaseOrder N))
    Γ ⊢[PRAAx] distanceBounded Y (qmul X factor) additionBudget (unit t) := by
  intro Y X factor
  let O := phaseOrder N
  let G := signed negative (phaseStep N f u)
  let J := holomorphicIndex N a b i
  let A := c*radialSquare N H b i
  let W := observation A (denominator N e) q
  let P := rootSample p O (remainder J O)
  have hO := order_positive N hN
  have hU := unit_positive (Γ := Γ) t
  have same := phase_congr p O _ _ _ hO (index_add negative N f u a b i hf)
  have join := distance_congr (qmul_commutative factor P) same (.eqRefl _) (.eqRefl _)
    (phase_product p O t G J hO hp)
  have near := distance_mul_left_one hU (observation_bound q A _ (denominator_positive N e hN he)) join
  exact distance_symmetric _ _ _ _ hU
    (distance_congr (qmul_associative W P factor).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) near)

/-- The literal horizontal difference quotient reads the original
signed Fourier derivative. The sample norm may use the geometric tail
denominator, so the growing frequency is charged only in the
quadratic radius. -/
theorem horizontal_quotient (negative : Bool) (p q N c e H t h f u R S x : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hu : Γ ⊢[PRAAx] le one u)
    (hS : Γ ⊢[PRAAx] le one S) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hh : Γ ⊢[PRAAx] le t h) (small : Γ ⊢[PRAAx] le (num 4*f*u) N)
    (hf : Γ ⊢[PRAAx] ZT.eq (halfIndex i) (signed negative f))
    (norm : Γ ⊢[PRAAx] bounded (holomorphicSample p q N c e H a b i) R S) :
    let X := holomorphicSample p q N c e H a b i
    let Y := holomorphicSample p q N c e H (a+ZT.ofNat u) b i
    let A := angleNumerator h (phaseStep N f u)
    let B := angleDenominator h (phaseOrder N)
    let Z := S*(B*B)
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint N u) (qsub Y X)) (qmul X (slope negative h f))
      (N*(additionBudget*Z+R*((A*A)*unit t+budget x*(B*B)))) (u*(Z*unit t)) := by
  intro X Y A B Z
  let U := unit t
  let O := phaseOrder N
  let v := phaseStep N f u
  let F := rootSample p O (remainder (signed negative v) O)
  let L := slope negative h f
  let G := qadd qone (qmul (radiusPoint u N) L)
  have hO := order_positive N hN
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ hO (pi_guard h).andE₁
  have hZ : Γ ⊢[PRAAx] le one Z := Common.one_le_mul _ _ hS (Common.one_le_mul _ _ hB hB)
  have hU := unit_positive (Γ := Γ) t
  have phase := phase_translate negative p q N c e H t f u a b i hN he hp hf
  have smallPhase := signed_step negative p t h v O x hO (small_phase_step N f u small) hp hh
  have paid := distance_mul_left hS (Common.one_le_mul _ _ (Common.one_le_mul _ _ hB hB) hU) norm smallPhase
  have first := distance_congr (.eqRefl Y) (.eqRefl (qmul X F)) (.eqRefl _) (one_mul U).eqSymm phase
  have d : Γ ⊢[PRAAx] S*((B*B)*U) ≐ Z*U := by unfold Z; ipra_ring
  have last := distance_congr (.eqRefl (qmul X F))
    (qmul_congr (.eqRefl X) (qadd_congr (.eqRefl _) (linear_argument negative h N f u hN))) (.eqRefl _) d paid
  have lin := distance_triangle_common_factor _ _ _ _ one _ Z U (le_refl one) hZ hU first last
  exact quotient_bound X Y L N u _ _ hN hu (Common.one_le_mul _ _ hZ hU)
    (distance_congr (.eqRefl _) (.eqRefl (qmul X G))
      (congrAdd (.eqRefl _) (Common.mul_one_right _)) (congrMul (one_mul Z) (.eqRefl _)) lin)

#print axioms horizontal_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHorizontalIncrement

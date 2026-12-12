import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHolomorphicIncrement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSignedPhaseLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeSamples

/-! The native phase of a lattice displacement is determined by its
real coordinate. The same wrapped estimate covers both coordinate
steps and their combined increment. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiVerticalPhase

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierPhasePoint (point)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_common_factor)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qone)
open TerminalVacuumJacobiGaugeCoordinates (base holomorphicIndex)
open TerminalVacuumJacobiGaugeSamples (rotation)
open TerminalVacuumJacobiHolomorphicIncrement (phase_increment)
open TerminalVacuumJacobiPhaseLinear (angleNumerator angleDenominator)
open TerminalVacuumJacobiSignedPhaseLinear (signed budget signed_step)
open TerminalVacuumJacobiSummand (halfIndex phaseOrder order_positive)
open TerminalVacuumSignedPhaseAdd (phase_product)
open TerminalVacuumSignedPhaseMod (phase_congr)
open TwistThetaGaussianSchedule (pi_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def step (N f u : PTm n) := num 4*N*f*u

def linear (negative : Bool) (h N f u : PTm n) :=
  point negative (angleNumerator h (step N f u)) (angleDenominator h (phaseOrder N))

def phaseCap : PTm n := pw (num 3) (num 8)

def budgetAt (x : PTm n) := TerminalVacuumSignedPhaseAdd.budget+phaseCap*budget x

private theorem index_add (negative : Bool) (N f u : PTm n) (a b i : ZT n)
    (hf : Γ ⊢[PRAAx] ZT.eq (halfIndex i) (signed negative f)) :
    Γ ⊢[PRAAx] ZT.eq
      (signed negative (step N f u)+holomorphicIndex N a b i-holomorphicIndex N a (b+ZT.ofNat u) i)
      (ZT.ofNat (phaseOrder N)*ZT.ofNat zero) := by
  have e := ZT.toZ_eq hf
  apply ZT.derive
  cases negative <;>
    simp only [holomorphicIndex,base,step,signed,Bool.false_eq_true,if_false,if_true,
      ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat] at e ⊢ <;>
    ipra_simps <;> linear_combination -(4*𝔞 N*𝔞 u)*e

/-- Linearize a wrapped native rotation using a known index increment. -/
theorem rotation_step (negative : Bool) (p t h N g x : PTm n) (J J' : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (smallPhase : Γ ⊢[PRAAx] le (num 8*g) (phaseOrder N))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (move : Γ ⊢[PRAAx] ZT.eq (signed negative g+J-J') (ZT.ofNat (phaseOrder N)*ZT.ofNat zero)) :
    let A := angleNumerator h g
    let B := angleDenominator h (phaseOrder N)
    Γ ⊢[PRAAx] distanceBounded (rotation p N J')
      (qmul (rotation p N J) (qadd qone (point negative A B)))
      (phaseCap*(A*A)*unit t+budgetAt x*(B*B)) ((B*B)*unit t) := by
  intro A B
  let O := phaseOrder N
  let G := signed negative (g)
  let F := rootSample p O (remainder G O)
  let P := rotation p N J
  let P' := rotation p N J'
  have hO := order_positive N hN
  have hU := unit_positive (Γ := Γ) t
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ hO (pi_guard h).andE₁
  have hBB := Common.one_le_mul _ _ hB hB
  have hBU := Common.one_le_mul _ _ hBB hU
  have same := phase_congr p O _ _ _ hO move
  have joined := distance_congr (qmul_commutative F P) same (.eqRefl _) (.eqRefl _)
    (phase_product p O t G J hO hp)
  have initial := distance_congr (.eqRefl P') (.eqRefl (qmul P F)) (.eqRefl _)
    (one_mul (unit t)).eqSymm (distance_symmetric _ _ _ _ hU joined)
  have localPhase := signed_step negative p t h (g) O x hO smallPhase hp hh
  have norm := root_sample_bounded p O (remainder J O) hO (le_of_lt (remainder_range _ _ hO))
  have expanded := distance_mul_left_one hBU norm localPhase
  have paid := distance_triangle_common_factor _ _ _ _ one _ (B*B) (unit t)
    (le_refl one) hBB hU initial expanded
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold budgetAt phaseCap; ipra_ring)
    (congrMul (one_mul _) (.eqRefl _)) paid

/-- The later native rotation is the earlier one times its local
imaginary linear factor, with a quadratic error in the signed angle. -/
theorem phase_step (negative : Bool) (p t h N f u x : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (small : Γ ⊢[PRAAx] le (num 4*f*u) N)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hh : Γ ⊢[PRAAx] le t h)
    (hf : Γ ⊢[PRAAx] ZT.eq (halfIndex i) (signed negative f)) :
    let A := angleNumerator h (step N f u)
    let B := angleDenominator h (phaseOrder N)
    Γ ⊢[PRAAx] distanceBounded
      (rotation p N (holomorphicIndex N a (b+ZT.ofNat u) i))
      (qmul (rotation p N (holomorphicIndex N a b i)) (qadd qone (linear negative h N f u)))
      (phaseCap*(A*A)*unit t+budgetAt x*(B*B)) ((B*B)*unit t) := by
  have smallPhase : Γ ⊢[PRAAx] le (num 8*step N f u) (phaseOrder N) := by
    unfold step phaseOrder
    ipra_le 8*𝔞 N*sl small+8*(𝔞 N)^2
  exact rotation_step negative p t h N (step N f u) x _ _ hN smallPhase hp hh
    (index_add negative N f u a b i hf)

/-- Simultaneous displacement uses the literal horizontal-plus-half-vertical phase. -/
theorem phase_step_at (negative : Bool) (p t h N f u v x : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (small : Γ ⊢[PRAAx] le (num 8*step N f (two*u+v)) (phaseOrder N))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (hf : Γ ⊢[PRAAx] ZT.eq (halfIndex i) (signed negative f)) :
    let A := angleNumerator h (step N f (two*u+v))
    let B := angleDenominator h (phaseOrder N)
    Γ ⊢[PRAAx] distanceBounded
      (rotation p N (holomorphicIndex N (a+ZT.ofNat u) (b+ZT.ofNat v) i))
      (qmul (rotation p N (holomorphicIndex N a b i)) (qadd qone (linear negative h N f (two*u+v))))
      (phaseCap*(A*A)*unit t+budgetAt x*(B*B)) ((B*B)*unit t) := by
  apply rotation_step _ _ _ _ _ _ _ _ _ hN small hp hh
  have changePhase := ZT.toZ_eq (phase_increment (Γ := Γ) N a b (ZT.ofNat u) (ZT.ofNat v) i)
  have modeSign := ZT.toZ_eq hf
  apply ZT.derive
  cases negative <;>
    simp only [step,base,signed,Bool.false_eq_true,if_false,if_true,
      ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat] at changePhase modeSign ⊢ <;>
    ipra_simps <;> linear_combination -changePhase-4*𝔞 N*(2*𝔞 u+𝔞 v)*modeSign

#print axioms phase_step
#print axioms phase_step_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiVerticalPhase

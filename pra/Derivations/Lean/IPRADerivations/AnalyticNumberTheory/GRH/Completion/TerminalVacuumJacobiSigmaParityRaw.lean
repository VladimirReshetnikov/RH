import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityWaves

/-! The Fourier mode names follow the literal Jacobi summands at all late clocks, independently for phase, decay and discriminant coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityRaw

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (negativeF negativeData)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiNamedPhaseAdd (name data mulData multiplication modulus)
open TerminalVacuumJacobiPhaseName (nameF)
open TerminalVacuumJacobiSigmaParityIndex (lane column frequency norm energy angle twist sign)
open TerminalVacuumJacobiSigmaRadialAdd (radial_add)
open TerminalVacuumJacobiSigmaReflectPhase (antipode negative_unit)
open TerminalVacuumJacobiSummand (phaseOrder order_positive wave)
open TerminalVacuumJacobiTransitionName (radialData radial_name)
open TerminalVacuumJacobiSigmaParityWaves (mode modeF mode_name pair pairF merge equal opposite)
open TerminalVacuumJacobiSigmaParityIndex (energies turns)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianNameArithmetic (multiplyModulus product_distance)
open GaussianNameBounds (U sample_bound)
open GaussianNameRingLaws (multiply_sample_error)
open GaussianRationalDistanceOrder (distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiCoefficient (numerator coefficient_range)
open TerminalVacuumJacobiPhaseName (against_name)
open TerminalVacuumJacobiSigmaParityWaves (positive denominator)
open TerminalVacuumJacobiSummand (sample phaseIndex)
open TerminalVacuumJacobiTransitionName (against_radial_name budget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def raw (N d : PTm n) (a b i : ZT n) :=
  mode N d (norm (wave N b i)) (phaseIndex N a b i)

def cost (N d : PTm n) (a b i : ZT n) :=
  let A := norm (wave N b i)
  let x := radialData (denominator N) A d
  let y := data (phaseOrder N) (phaseIndex N a b i)
  (multiplyModulus tF nameF x y+one)+(budget d A*U nameF y+two*productBudget)

theorem read (N d p q r j : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor j) p)
    (hq : Γ ⊢[PRAAx] le j q) (hr : Γ ⊢[PRAAx] le j r) :
    Γ ⊢[PRAAx] distanceBounded (ap2 modeF j (raw N d a b i))
      (sample p q N (numerator d r) (TerminalVacuumJacobiCoefficient.denominator r) a b i)
      (cost N d a b i) (unit j) := by
  let A := norm (wave N b i)
  let D := denominator N
  let P := phaseOrder N
  let v := phaseIndex N a b i
  let x := radialData D A d
  let y := data P v
  have hD := positive N hN
  have hP := order_positive N hN
  have hU := unit_positive (Γ := Γ) j
  have hx := radial_name D A d hD hd
  have hy := name P v hP
  have start := multiply_sample_error tF nameF x y j hx hy
  have radial := against_radial_name q r D A d j j hD hd hr hq (le_refl _)
  have phase := against_name p P (remainder v P) j j hP (le_of_lt (remainder_range _ _ hP)) hp (le_refl _)
  have cmp := product_distance _ _ _ _ _ _ _ _ _ hU
    (distance_symmetric _ _ _ _ hU radial) (distance_symmetric _ _ _ _ hU phase)
    (sample_bound nameF y j hy)
    (observation_bound q (numerator d r*A) _ (Common.one_le_mul _ _ (coefficient_range d r hd).andE₁ hD))
  exact distance_triangle_same _ _ _ _ _ _ hU start cmp

#print axioms read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityRaw

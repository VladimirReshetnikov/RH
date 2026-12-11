import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddCofinalGaussian

/-! Choose the odd Fourier mesh before reading a conductor residue.
An external accuracy floor advances the spatial height, Gaussian clock,
whole-line cutoff and rational π observation simultaneously. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddMeshSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianEvenMomentWholeLine (endpoints_cofinal query)
open GaussianFastValueCut (exponent)
open GaussianFourierCandidateErrorBudget (candidateClockCost)
open GaussianFourierFrequencyErrorBudget (frequencyClockCost)
open GaussianFourierGridRate (rounding)
open GaussianFourierOddPeriodizationTail (clockCost)
open TwistThetaFrozenSpatialQuadrature (radius cellBudget)
open TwistThetaOddFejerCofinal (precision)
open TwistThetaOddFejerFunding (modeFloor accuracyFloor panelFloor grid_funded)
open TwistThetaOddPeriodizedCofinalFourier (grid phaseClock piClock)
open TwistThetaPeriodizedCofinalFourier (chart ratioCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Only the frequency count must be a multiple of the conductor.
The requested bound may depend on the already fixed reciprocal prefix. -/
def blocks (t c d B : PTm n) : PTm n := modeFloor t c d+B

theorem modes (P t c d B : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    let j := blocks t c d B
    Γ ⊢[PRAAx] le one j ⋏ le (modeFloor t c d) (P*j) ⋏ le B (P*j) := by
  intro j
  have hj : Γ ⊢[PRAAx] le j (P*j) := le_congr (one_mul j) (.eqRefl _) (mul_le_mul_right j hP)
  exact .andI (le_trans (Common.one_le_succ _) (le_add_right _ _))
    (.andI (le_trans (le_add_right _ _) hj) (le_trans (le_add_left _ _) hj))

private theorem advance (a J c d x M : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    let g := grid M a J c d x
    Γ ⊢[PRAAx] le a g.cutoff ⋏ le a g.height ⋏ le a (piClock a J c d x) ⋏ le a g.clock := by
  intro g
  let B := ratioCap J
  let u := g.residual+num 3
  let R := g.phaseRadius
  let N := g.spatialPanels
  let E := g.spatialDenominator
  let F := g.frequencyPanels
  let A := rounding R*N+num 12*(d*((E*N)*(E*N)))+frequencyClockCost a R F g.height+
    candidateClockCost a (num 18*g.height) F
  have first : Γ ⊢[PRAAx] le a (exponent (num 24) a) := le_add_right _ _
  have cut : Γ ⊢[PRAAx] le a g.cutoff :=
    le_trans first (le_trans (le_add_right _ (exponent (num 18*B) u)) (le_add_right _ _))
  have phase : Γ ⊢[PRAAx] le a (phaseClock a J c d) := le_add_right _ _
  have residual : Γ ⊢[PRAAx] le a g.residual := le_add_right _ _
  have late : Γ ⊢[PRAAx] le (succ u) (exponent A (succ u)) := le_add_right _ _
  have value : Γ ⊢[PRAAx] le a (succ u) :=
    le_trans residual (le_trans (le_add_right _ _) (le_succ_self u))
  exact .andI cut (.andI (le_trans cut (endpoints_cofinal g.cutoff zero c d hd).andE₂)
    (.andI (le_trans phase (le_add_right _ _))
      (le_trans value (le_trans late (le_add_left _ (query g.cutoff zero c d))))))

def accuracy (t J c d B : PTm n) : PTm n := accuracyFloor t J c d+B

/-- At this accuracy the original spatial tail is paid in addition
to the externally requested lower bounds on all four parameters. -/
theorem funded (t J c d x B : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hm : Γ ⊢[PRAAx] le (modeFloor t c d) J) :
    let a := accuracy t J c d B
    let M := panelFloor t a J c d
    let g := grid M a J c d x
    Γ ⊢[PRAAx] le (accuracyFloor t J c d) a ⋏ le B g.cutoff ⋏ le B g.height ⋏
      le B (piClock a J c d x) ⋏ le B g.clock ⋏ le (clockCost c g.height) (unit g.clock) := by
  intro a M g
  have enough : Γ ⊢[PRAAx] le (accuracyFloor t J c d) a := le_add_right _ _
  have floor : Γ ⊢[PRAAx] le B a := le_add_left _ _
  ipra_rcases advance a J c d x M hd as ⟨cut, height, pi, clock⟩
  ipra_rcases grid_funded t a J c d x M hd hm enough (le_refl _) as ⟨_, _, _, _, _, tail, _, _⟩
  exact .andI enough (.andI (le_trans floor cut) (.andI (le_trans floor height)
    (.andI (le_trans floor pi) (.andI (le_trans floor clock) tail))))

def phase (t a J c d x M E : PTm n) : PTm n :=
  let g := grid M a J c d x
  let R := (g.spatialDenominator*g.spatialPanels)*J
  E + RetainedCharacterDyadicRadius.phaseClock zero +
    phasePrecisionFloor (phaseClock a J c d) + precision t R J c d

/-- Fix the phase last, allowing the independent Gauss energy floor E. -/
theorem phase_guards (t a J c d x M E : PTm n) :
    let g := grid M a J c d x
    let R := (g.spatialDenominator*g.spatialPanels)*J
    let l := phase t a J c d x M E
    Γ ⊢[PRAAx] le E l ⋏ le (RetainedCharacterDyadicRadius.phaseClock zero) l ⋏
      le (phasePrecisionFloor (phaseClock a J c d)) l ⋏ le (precision t R J c d) l := by
  intro g R l
  exact .andI (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _)))
    (.andI (le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_add_right _ _)))
      (.andI (le_trans (le_add_left _ _) (le_add_right _ _)) (le_add_left _ _)))

#print axioms modes
#print axioms funded
#print axioms phase_guards

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddMeshSchedule

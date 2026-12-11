import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierOddPeriodizationTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerGaussianGridFunding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddPeriodizedCofinalFourier

/-! The odd periodization uses a fixed spatial head for the modulus of
continuity and a longer finite period for the Fourier coefficients. The
mode count is free to be a multiple of the conductor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddFejerFunding

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootConjugateComplement (innerProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit)
open GaussianCompactRiemannName (dyadic_monotone)
open GaussianFastValueCut (exponent query_budget)
open GaussianFourierOddPeriodizationTail (clockCost)
open TwistThetaFejerCofinalInputs (phase_funded)
open TwistThetaFejerCyclicSupport (farWeightNumerator)
open TwistThetaFejerFixedHead (headNorm)
open TwistThetaFejerGaussianGridFunding (grid_funded_at)
open TwistThetaGaussParseval (gramBudget)
open TwistThetaGaussianPeriodizedFejer (phaseBudget)
open TwistThetaOddPeriodizedCofinalFourier (grid piClock panelMultiplier)
open TwistThetaPeriodizedCofinalFourier (chart ratioCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def head (t d : PTm n) : PTm n := succ (num 108*(d*d)*unit t)

def headRadius (N d : PTm n) : PTm n := num 4*(N*N)+num 48*(d*d)
ipra_subst headRadius

def collarCharge (c d N : PTm n) : PTm n := num 64*c*N*N*N+num 8*N*d
ipra_subst collarCharge

def collar (t c d : PTm n) : PTm n := succ (collarCharge c d (head t d)*unit t)

def localClock (t N : PTm n) : PTm n := num 56*(N*N)*unit t
ipra_subst localClock [unit]

def modeFloor (t c d : PTm n) : PTm n :=
  succ (farWeightNumerator (collar t c d)*(two*headRadius (head t d) d)*unit t)

theorem head_funded (t c d : PTm n) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] le (num 108*(d*d)*unit t) ((c*c)*head t d) := by
  have step : Γ ⊢[PRAAx] le (num 108*(d*d)*unit t) (head t d) := le_succ_self _
  ipra_le sl step+𝔞 (head t d)*(𝔞 c+1)*sl hc

def coefficientError (J c d : PTm n) : PTm n := num 6*(two*c)+d+(d*ratioCap J)*num 3

def accuracyFloor (t J c d : PTm n) : PTm n :=
  head t d+num 28*head t d*unit t+exponent (J*(num 3*coefficientError J c d)) t

def panelFloor (t a J c d : PTm n) : PTm n :=
  TwistThetaPeriodizedCofinalFourier.panelMultiplier a J c d+panelMultiplier a J c d+
    clockCost c (chart a J c d).height+localClock t (head t d)

/-- At any larger common mesh the original odd Fourier theorem applies.
The same mesh pays the entire tail and the fixed-head variation clock. -/
theorem grid_funded (t a J c d x M : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (modes : Γ ⊢[PRAAx] le (modeFloor t c d) J)
    (accuracy : Γ ⊢[PRAAx] le (accuracyFloor t J c d) a)
    (mesh : Γ ⊢[PRAAx] le (panelFloor t a J c d) M) :
    let g := grid M a J c d x
    let P := (g.spatialDenominator*g.spatialPanels)*J
    let N := head t d
    Γ ⊢[PRAAx] le one J ⋏ le J P ⋏ le N g.height ⋏ le one (g.spatialDenominator*g.spatialPanels) ⋏
      le (panelMultiplier a J c d) M ⋏ le (clockCost c g.height) (unit g.clock) ⋏
      le (localClock t N) (unit g.clock) ⋏ le (J*(num 3*coefficientError J c d)*unit t) (unit a) := by
  intro g P N
  let U := TwistThetaPeriodizedCofinalFourier.panelMultiplier a J c d
  let V := panelMultiplier a J c d
  let C := clockCost c (chart a J c d).height
  let B := localClock t N
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_succ _
  have hJ := le_trans (Common.one_le_succ _) modes
  have fund : Γ ⊢[PRAAx] le (N+num 28*N*unit t) a := le_trans (le_add_right _ _) accuracy
  have coefficient := le_trans (query_budget (J*(num 3*coefficientError J c d)) t)
    (dyadic_monotone _ a (le_trans (le_add_left _ _) accuracy))
  change Γ ⊢[PRAAx] le (U+V+C+B) M at mesh
  have hU : Γ ⊢[PRAAx] le U M := by ipra_le sl mesh+𝔞 V+𝔞 C+𝔞 B
  have hV : Γ ⊢[PRAAx] le V M := by ipra_le sl mesh+𝔞 U+𝔞 C+𝔞 B
  have hC : Γ ⊢[PRAAx] le C M := by ipra_le sl mesh+𝔞 U+𝔞 V+𝔞 B
  have hB : Γ ⊢[PRAAx] le B M := le_trans (le_add_left _ _) mesh
  ipra_rcases grid_funded_at t a J N c d (piClock a J c d x) M hJ hN hd fund hU as ⟨⟨⟨size, range⟩, _⟩, stride, hour⟩
  exact .andI hJ (.andI size (.andI range (.andI stride (.andI hV
    (.andI (le_trans hC hour) (.andI (le_trans hB hour) coefficient))))))

def phaseClock (t P J H A : PTm n) : PTm n :=
  TwistThetaFejerCofinalInputs.phaseClock t P J A A zero H

/-- One phase clock pays both the Fejér kernel mass and the translated
spectrum. The original Fourier coefficient clock can be imposed separately. -/
theorem phase_funded_at (p t P J H A : PTm n)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock t P J H A)) p) :
    let s := phaseClock t P J H A
    Γ ⊢[PRAAx] phaseBudget p s P J H ⋏ le (separationPrecision P) s ⋏
      le (A*((J*J)*gramBudget P)*unit t) (unit s) ⋏
      le (J*(A*innerProductBudget+A*cyclicProductBudget)*unit t) (unit s) := by
  intro s
  ipra_rcases phase_funded (Γ := Γ) t P J A A zero H zero as ⟨budget, sep, _, mass, pairs⟩
  have size : Γ ⊢[PRAAx] le A (headNorm A zero) := by unfold headNorm; ipra_le 3*𝔞 A
  have cap : Γ ⊢[PRAAx] le cyclicProductBudget innerProductBudget := le_add_left _ _
  have total : Γ ⊢[PRAAx] le (A*innerProductBudget+A*cyclicProductBudget) ((num 4*A)*innerProductBudget) := by
    ipra_le 𝔞 A*sl cap+2*𝔞 A*𝔞 innerProductBudget
  exact .andI (.andI hp budget.andE₂) (.andI sep (.andI
    (le_trans (mul_le_mul_right _ (mul_le_mul_right _ size)) mass)
    (le_trans (mul_le_mul_right _ (mul_le_mul_left _ total)) pairs)))

#print axioms grid_funded
#print axioms phase_funded_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddFejerFunding

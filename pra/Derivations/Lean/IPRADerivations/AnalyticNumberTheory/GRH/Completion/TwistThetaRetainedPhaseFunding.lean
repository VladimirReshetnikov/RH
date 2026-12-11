import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedGaussClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaBilateralDualPrefix

/-! Pay the spatial reflection, bilateral Fourier, and Gauss energy
errors at one character phase precision. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedPhaseFunding

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterHalfTurnReadback (halfTurnClock)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RawExponentTableProgram (totientT)
open TwistThetaBilateralDualPrefix (bilateralBudget)
open TwistThetaNativeClassParity (reflectionBudget)
open TwistThetaRetainedGaussClock (energyBits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseBits (q d K N t D : PTm n) : PTm n :=
  energyBits q d D+binaryLength (((q*d*K)*reflectionBudget+num 16*bilateralBudget q d N)*unit t)

def characterFloor (q s f : PTm n) : PTm n :=
  f+phasePrecisionFloor s+halfTurnClock (totientT q) s

theorem character_funds (q s f : PTm n) :
    let c := characterFloor q s f
    Γ ⊢[PRAAx] le f c ⋏ le (phasePrecisionFloor s) c ⋏ le (halfTurnClock (totientT q) s) c := by
  intro c
  exact .andI (le_trans (le_add_right _ _) (le_add_right _ _))
    (.andI (le_trans (le_add_left _ _) (le_add_right _ _)) (le_add_left _ _))

theorem phase_funds (q d K N t D : PTm n) :
    let s := phaseBits q d K N t D
    Γ ⊢[PRAAx] le (energyBits q d D) s ⋏ le (separationPrecision (totientT q)) s ⋏
      le ((q*d*K)*reflectionBudget*unit t) (unit s) ⋏
      le ((num 16*bilateralBudget q d N)*unit t) (unit s) := by
  intro s
  let A := (q*d*K)*reflectionBudget
  let B := num 16*bilateralBudget q d N
  let E := energyBits q d D
  let f := binaryLength ((A+B)*unit t)
  have past : Γ ⊢[PRAAx] le E s := le_add_right E f
  have root : Γ ⊢[PRAAx] le (separationPrecision (totientT q)) E :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have total : Γ ⊢[PRAAx] le ((A+B)*unit t) (unit s) :=
    le_trans (binary_length_correct _).andE₁ (GaussianExponentialReference.unit_monotone (le_add_left f E))
  exact .andI past (.andI (le_trans root past) (.andI
    (le_trans (mul_le_mul_right (unit t) (le_add_right A B)) total)
    (le_trans (mul_le_mul_right (unit t) (le_add_left B A)) total)))

#print axioms phase_funds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedPhaseFunding

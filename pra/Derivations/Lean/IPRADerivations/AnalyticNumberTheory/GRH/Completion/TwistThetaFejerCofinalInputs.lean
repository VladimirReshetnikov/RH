import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerFixedHeadPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerPairAssembly

/-! Choose the fixed Gaussian head, local angular collar, and number
of Fejér modes before choosing the evaluated period grid. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerCofinalInputs

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootComplement (complementProductBudget)
open CharacterRootConjugateComplement (innerProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (dyadic_monotone)
open GaussianCyclicRootChord (denominator reserve)
open GaussianFastValueCut (exponent query_budget)
open TwistThetaFejerCyclicSupport (farWeightNumerator)
open TwistThetaFejerFixedHead (headNorm)
open TwistThetaGaussParseval (gramBudget)
open TwistThetaGaussianPeriodizedFejer (phaseBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def head (t d : PTm n) : PTm n := succ (num 32*d*unit t)

def collar (t c d : PTm n) : PTm n := succ (num 32*c*head t d*head t d*unit t)

def modes (t c d : PTm n) : PTm n :=
  succ (farWeightNumerator (collar t c d)*(two*headNorm (head t d) d)*unit t)

def accuracy (t c d : PTm n) : PTm n :=
  head t d+num 28*head t d*unit t+exponent (num 9*modes t c d) t

theorem head_funded (t c d : PTm n) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] le (num 32*d*unit t) (c*head t d) := by
  unfold head
  ipra_le (𝔞 (num 32*d*unit t)+1)*sl hc+1

theorem collar_funded (t c d : PTm n) :
    Γ ⊢[PRAAx] le (num 32*c*head t d*head t d*unit t) (collar t c d) :=
  le_succ_self _

theorem far_funded (t c d : PTm n) :
    Γ ⊢[PRAAx] le (farWeightNumerator (collar t c d)*(two*headNorm (head t d) d)*unit t) (modes t c d) :=
  le_succ_self _

theorem length_funded (t c d : PTm n) :
    Γ ⊢[PRAAx] le (head t d+num 28*head t d*unit t) (accuracy t c d) :=
  le_add_right _ _

theorem gaussian_pair_funded (t c d : PTm n) :
    Γ ⊢[PRAAx] le (num 9*modes t c d*unit t) (unit (accuracy t c d)) :=
  le_trans (query_budget _ _) (dyadic_monotone _ _ (le_add_left _ _))

def phaseAmount (P M K N d H : PTm n) : PTm n :=
  reserve P+((two*denominator P)*(one+pw (num 3) (num 8)*two))+
  ((two*denominator H)*complementProductBudget)+M*cyclicProductBudget+
  headNorm N d*((M*M)*gramBudget P)+M*((num 4*K)*innerProductBudget)

def phaseClock (t P M K N d H : PTm n) : PTm n :=
  separationPrecision P+exponent (phaseAmount P M K N d H) t

def phaseInput (s earlier : PTm n) : PTm n := phasePrecisionFloor (s+earlier)

/-- The period-grid phase can be chosen after the mesh and after the
earlier phase-freeze clock. It pays the far bound, mass, and all pair errors. -/
theorem phase_funded (t P M K N d H earlier : PTm n) :
    let s := phaseClock t P M K N d H
    let p := phaseInput s earlier
    Γ ⊢[PRAAx] phaseBudget p s P M H ⋏
      (le (separationPrecision P) s ⋏ le (phasePrecisionFloor earlier) p ⋏
        le (headNorm N d*((M*M)*gramBudget P)*unit t) (unit s) ⋏
        le (M*((num 4*K)*innerProductBudget)*unit t) (unit s)) := by
  intro s p
  let A := reserve P
  let B := (two*denominator P)*(one+pw (num 3) (num 8)*two)
  let C := (two*denominator H)*complementProductBudget
  let D := M*cyclicProductBudget
  let E := headNorm N d*((M*M)*gramBudget P)
  let F := M*((num 4*K)*innerProductBudget)
  let L := A+B+C+D+E+F
  have maxClock : Γ ⊢[PRAAx] le (exponent L t) s := le_add_left _ _
  have paid : Γ ⊢[PRAAx] le (L*unit t) (unit s) :=
    le_trans (query_budget _ _) (dyadic_monotone _ _ maxClock)
  have unitCancel : Γ ⊢[PRAAx] le L (L*unit t) :=
    le_congr (Common.mul_one_right L) (.eqRefl _) (mul_le_mul_left L (unit_positive t))
  have terms := le_trans unitCancel paid
  have reservePaid : Γ ⊢[PRAAx] le A (unit s) :=
    le_trans (by unfold L; ipra_le 𝔞 B+𝔞 C+𝔞 D+𝔞 E+𝔞 F) terms
  have chordPaid : Γ ⊢[PRAAx] le B (unit s) :=
    le_trans (by unfold L; ipra_le 𝔞 A+𝔞 C+𝔞 D+𝔞 E+𝔞 F) terms
  have complementPaid : Γ ⊢[PRAAx] le C (unit s) :=
    le_trans (by unfold L; ipra_le 𝔞 A+𝔞 B+𝔞 D+𝔞 E+𝔞 F) terms
  have multiplyPaid : Γ ⊢[PRAAx] le D (unit s) :=
    le_trans (by unfold L; ipra_le 𝔞 A+𝔞 B+𝔞 C+𝔞 E+𝔞 F) terms
  have massPaid : Γ ⊢[PRAAx] le (E*unit t) (unit s) :=
    le_trans (mul_le_mul_right _ (by unfold L; ipra_le 𝔞 A+𝔞 B+𝔞 C+𝔞 D+𝔞 F)) paid
  have pairsPaid : Γ ⊢[PRAAx] le (F*unit t) (unit s) :=
    le_trans (mul_le_mul_right _ (le_add_left F (A+B+C+D+E))) paid
  have hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p := by
    unfold p phaseInput phasePrecisionFloor
    ipra_le 𝔞 earlier
  have earlierPaid : Γ ⊢[PRAAx] le (phasePrecisionFloor earlier) p := by
    unfold p phaseInput phasePrecisionFloor
    ipra_le 𝔞 s
  exact .andI (.andI hp (.andI reservePaid (.andI chordPaid (.andI complementPaid multiplyPaid))))
    (.andI (le_add_right _ _) (.andI earlierPaid (.andI massPaid pairsPaid)))

#print axioms phase_funded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerCofinalInputs

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiJointQuotientSchedule

/-! An independent CM precision reserve advances the joint quotient
observation without enlarging its Fourier cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiLateQuotientSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiAcrossQuotient (minimumIndex)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiGaugeNameQuotient (valueAccuracy)
open TerminalVacuumJacobiJointQuotientSchedule (Schedule schedule valueBudget derivativeBudget)
open TerminalVacuumJacobiNormalizedVerticalQuotient (observationFloor)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def later (N d H B A E t : PTm n) : Schedule n :=
  let S := schedule N d H B A E
  let r := S.coefficient+t
  let K := succ S.lastMode
  let L := S.originIndex
  let c := numerator d r
  let e := denominator r
  let W := gaussianClock c e L+two*c*(succ L*succ L)
  ⟨S.lastMode,L,phasePrecisionFloor r,r+num 6*K,r,phasePrecisionFloor r+phaseFloor n,r+binaryLength W⟩

/-- The cutoff is unchanged while all actual observations pay an
extra independent CM precision floor. -/
theorem paid (N d H B A E t : PTm n) :
    let S := later N d H B A E t
    let K := succ S.lastMode
    Γ ⊢[PRAAx]
      TerminalVacuumJacobiNormalizedGaugeCofinal.ready S.phase S.radial S.originPhase S.originRadial
        S.coefficient N d H K S.originIndex (valueAccuracy A E) ⋏
      TerminalVacuumJacobiNormalizedDerivativeCofinal.ready S.phase S.radial S.originPhase S.originRadial
        S.coefficient N d H B K S.originIndex E ⋏
      le (minimumIndex A) S.lastMode ⋏ le (phasePrecisionFloor (observationFloor N K)) S.phase ⋏
      le (observationFloor N K) S.coefficient ⋏ le (observationFloor N K) S.radial ⋏ le (num 6*K) S.radial ⋏
      le t S.coefficient := by
  intro S K
  let prev := schedule N d H B A E
  let r := S.coefficient
  let G := gaussianClock (numerator d r) (denominator r) S.originIndex
  let W := two*numerator d r*(succ S.originIndex*succ S.originIndex)
  have floor : Γ ⊢[PRAAx] le prev.coefficient r := le_add_right _ _
  have hq : Γ ⊢[PRAAx] le r S.radial := le_add_right _ _
  have h6 : Γ ⊢[PRAAx] le (num 6*K) S.radial := le_add_left _ _
  have kg : Γ ⊢[PRAAx] le (G+W) (unit S.originRadial) :=
    le_trans (binary_length_correct (G+W)).andE₁ (unit_monotone (le_add_left _ _))
  have old := TerminalVacuumJacobiJointQuotientSchedule.paid (Γ := Γ) N d H B A E
  ipra_obtain ⟨val,deriv,high,_hp,hh,_hq,_tail⟩ := old
  have raw (T J : PTm n)
      (head : Γ ⊢[PRAAx] le J K) (old : Γ ⊢[PRAAx] le T prev.coefficient) :
      Γ ⊢[PRAAx] le J K ⋏ le (phasePrecisionFloor T) S.phase ⋏ le T S.radial ⋏ le T r ⋏ le (num 6*K) S.radial := by
    have atR := le_trans old floor
    exact .andI head (.andI (add_le_add_right _ atR) (.andI (le_trans atR hq) (.andI atR h6)))
  have origin (F : PTm n)
      (old : Γ ⊢[PRAAx] TerminalVacuumJacobiFullCofinal.ready prev.originPhase prev.originRadial
        prev.coefficient one d (succ S.originIndex) F) :
      Γ ⊢[PRAAx] TerminalVacuumJacobiFullCofinal.ready S.originPhase S.originRadial r one d (succ S.originIndex) F := by
    ipra_obtain ⟨cut,_p,_q,base,_hour⟩ := old
    have atR := le_trans base floor
    exact .andI cut (.andI (le_trans (add_le_add_right _ atR) (le_add_right _ _))
      (.andI (le_trans atR (le_add_right _ _)) (.andI atR (le_trans (le_add_left _ _) kg))))
  have g : Γ ⊢[PRAAx] le (phaseFloor n) S.originPhase := le_add_left _ _
  have k : Γ ⊢[PRAAx] le G (unit S.originRadial) := le_trans (le_add_right _ _) kg
  have valueRows : Γ ⊢[PRAAx] TerminalVacuumJacobiGaugeCofinal.ready S.phase S.radial r N d H K (valueBudget d A E) :=
    raw _ _ val.andE₁.andE₁ val.andE₁.andE₂.andE₂.andE₂.andE₁
  have derivRows : Γ ⊢[PRAAx] TerminalVacuumJacobiDerivativeCofinal.ready S.phase S.radial r N d H B K (derivativeBudget d B E) :=
    raw _ _ deriv.andE₁.andE₁ deriv.andE₁.andE₂.andE₂.andE₂.andE₁
  have here := le_trans hh floor
  exact .andI (.andI valueRows (.andI (origin _ val.andE₂.andE₁) (.andI g k)))
    (.andI (.andI derivRows (.andI (origin _ deriv.andE₂.andE₁) (.andI g k)))
      (.andI high (.andI (add_le_add_right _ here)
        (.andI here (.andI (le_trans here hq) (.andI h6 (le_add_left _ _)))))))

#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiLateQuotientSchedule

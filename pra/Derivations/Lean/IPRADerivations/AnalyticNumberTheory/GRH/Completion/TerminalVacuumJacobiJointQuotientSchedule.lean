import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeNameQuotient

/-! One computed observation pays the native value and derivative
comparison rates at their distinct requested accuracies. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiJointQuotientSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiAcrossQuotient (minimumIndex)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiGaugeNameQuotient (valueAccuracy)
open TerminalVacuumJacobiNormalizedVerticalQuotient (observationFloor)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Schedule (n : ℕ) where
  lastMode : PTm n
  originIndex : PTm n
  phase : PTm n
  radial : PTm n
  coefficient : PTm n
  originPhase : PTm n
  originRadial : PTm n

def valueBudget (d A E : PTm n) :=
  TerminalVacuumJacobiNormalizedGaugeCofinal.cost d*valueAccuracy A E

def derivativeBudget (d B E : PTm n) :=
  TerminalVacuumJacobiNormalizedDerivativeCofinal.cost d B*E

def schedule (N d H B A E : PTm n) : Schedule n :=
  let V := valueBudget d A E
  let D := derivativeBudget d B E
  let J := (TerminalVacuumJacobiGaugeCofinal.head V+TerminalVacuumJacobiDerivativeCofinal.head B D)+minimumIndex A
  let L := TerminalVacuumJacobiCofinal.head V+TerminalVacuumJacobiCofinal.head D
  let K := succ J
  let R := (TerminalVacuumJacobiGaugeCofinal.clock N d H V+TerminalVacuumJacobiDerivativeCofinal.clock N d H B D)+
    (TerminalVacuumJacobiFullCofinal.clock one d V+TerminalVacuumJacobiFullCofinal.clock one d D)+observationFloor N K
  let c := numerator d R
  let e := denominator R
  let W := gaussianClock c e L+two*c*(succ L*succ L)
  ⟨J,L,phasePrecisionFloor R,R+num 6*K,R,phasePrecisionFloor R+phaseFloor n,R+binaryLength W⟩

/-- The two requested precisions and the relative displacement reserve
are paid at one shared original window, with a separately paid origin. -/
theorem paid (N d H B A E : PTm n) :
    let S := schedule N d H B A E
    let K := succ S.lastMode
    Γ ⊢[PRAAx]
      TerminalVacuumJacobiNormalizedGaugeCofinal.ready S.phase S.radial S.originPhase S.originRadial
        S.coefficient N d H K S.originIndex (valueAccuracy A E) ⋏
      TerminalVacuumJacobiNormalizedDerivativeCofinal.ready S.phase S.radial S.originPhase S.originRadial
        S.coefficient N d H B K S.originIndex E ⋏
      le (minimumIndex A) S.lastMode ⋏ le (phasePrecisionFloor (observationFloor N K)) S.phase ⋏
      le (observationFloor N K) S.coefficient ⋏ le (observationFloor N K) S.radial ⋏ le (num 6*K) S.radial := by
  intro S K
  let V := valueBudget d A E
  let D := derivativeBudget d B E
  let Jv := TerminalVacuumJacobiGaugeCofinal.head V
  let Jd := TerminalVacuumJacobiDerivativeCofinal.head B D
  let Lv := TerminalVacuumJacobiCofinal.head V
  let Ld := TerminalVacuumJacobiCofinal.head D
  let Uv := TerminalVacuumJacobiGaugeCofinal.clock N d H V
  let Ud := TerminalVacuumJacobiDerivativeCofinal.clock N d H B D
  let Ov := TerminalVacuumJacobiFullCofinal.clock one d V
  let Od := TerminalVacuumJacobiFullCofinal.clock one d D
  let K0 := observationFloor N K
  let r := S.coefficient
  let G := gaussianClock (numerator d r) (denominator r) S.originIndex
  let W := two*numerator d r*(succ S.originIndex*succ S.originIndex)
  have leK : Γ ⊢[PRAAx] le S.lastMode K := le_succ_self _
  have headV : Γ ⊢[PRAAx] le Jv K := le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) leK
  have headD : Γ ⊢[PRAAx] le Jd K := le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) leK
  have atV : Γ ⊢[PRAAx] le Uv r := le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) (le_add_right _ _)
  have atD : Γ ⊢[PRAAx] le Ud r := le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) (le_add_right _ _)
  have atOv : Γ ⊢[PRAAx] le Ov r := le_trans (le_trans (le_add_right _ _) (le_add_left _ _)) (le_add_right _ _)
  have atOd : Γ ⊢[PRAAx] le Od r := le_trans (le_trans (le_add_left _ _) (le_add_left _ _)) (le_add_right _ _)
  have atK : Γ ⊢[PRAAx] le K0 r := le_add_left _ _
  have hq : Γ ⊢[PRAAx] le r S.radial := le_add_right _ _
  have h6 : Γ ⊢[PRAAx] le (num 6*K) S.radial := le_add_left _ _
  have kg : Γ ⊢[PRAAx] le (G+W) (unit S.originRadial) :=
    le_trans (binary_length_correct (G+W)).andE₁ (unit_monotone (le_add_left _ _))
  have base (T : PTm n) (hour : Γ ⊢[PRAAx] le (TerminalVacuumJacobiFullCofinal.clock one d T) r)
      (cut : Γ ⊢[PRAAx] le (TerminalVacuumJacobiCofinal.head T) S.originIndex) :
      Γ ⊢[PRAAx] TerminalVacuumJacobiFullCofinal.ready S.originPhase S.originRadial r one d (succ S.originIndex) T := by
    have hP : Γ ⊢[PRAAx] le (phasePrecisionFloor (TerminalVacuumJacobiFullCofinal.clock one d T)) S.originPhase :=
      le_trans (add_le_add_right _ hour) (le_add_right _ _)
    have hQ : Γ ⊢[PRAAx] le (TerminalVacuumJacobiFullCofinal.clock one d T) S.originRadial :=
      le_trans hour (le_add_right _ _)
    exact .andI (le_trans cut (le_succ_self _))
      (.andI hP (.andI hQ (.andI hour (le_trans (le_add_left _ _) kg))))
  have rawV : Γ ⊢[PRAAx] TerminalVacuumJacobiGaugeCofinal.ready S.phase S.radial r N d H K V :=
    .andI headV (.andI (add_le_add_right _ atV) (.andI (le_trans atV hq) (.andI atV h6)))
  have rawD : Γ ⊢[PRAAx] TerminalVacuumJacobiDerivativeCofinal.ready S.phase S.radial r N d H B K D :=
    .andI headD (.andI (add_le_add_right _ atD) (.andI (le_trans atD hq) (.andI atD h6)))
  have g : Γ ⊢[PRAAx] le (phaseFloor n) S.originPhase := le_add_left _ _
  have k : Γ ⊢[PRAAx] le G (unit S.originRadial) := le_trans (le_add_right _ _) kg
  exact .andI (.andI rawV (.andI (base V atOv (le_add_right _ _)) (.andI g k)))
    (.andI (.andI rawD (.andI (base D atOd (le_add_left _ _)) (.andI g k)))
      (.andI (le_add_left _ _) (.andI (add_le_add_right _ atK) (.andI atK (.andI (le_trans atK hq) h6)))))

#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiJointQuotientSchedule

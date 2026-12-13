import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeValueSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeSchedule

/-! One finite CM observation pays the original Jacobi series, the
damped holomorphic series, and their multiplicative gauge comparison. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeIdentificationSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiGaugeWindow (rowBudget)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)
open TerminalVacuumJacobiOriginApartUniform (cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Schedule (n : ℕ) where
  cutoff : PTm n
  originIndex : PTm n
  phase : PTm n
  radial : PTm n
  coefficient : PTm n

def comparisonClock (d K E : PTm n) := binaryLength (cap d*(K*rowBudget)*E)

def schedule (N d H E j : PTm n) : Schedule n :=
  let O := TerminalVacuumJacobiNormalizedCofinal.cost d*E
  let G := TerminalVacuumJacobiNormalizedGaugeCofinal.cost d*E
  let K := TerminalVacuumJacobiCofinal.head O+TerminalVacuumJacobiGaugeCofinal.head G
  let L := TerminalVacuumJacobiCofinal.head O+TerminalVacuumJacobiCofinal.head G
  let t := comparisonClock d K E
  let r := (TerminalVacuumJacobiFullCofinal.clock N d O+TerminalVacuumJacobiGaugeCofinal.clock N d H G)+
    (TerminalVacuumJacobiFullCofinal.clock one d O+TerminalVacuumJacobiFullCofinal.clock one d G)+(t+j)
  let c := numerator d r
  let e := denominator r
  let D := (gaussianClock c e L+two*c*(succ L*succ L))+two*c*(K*K)
  ⟨K,L,phasePrecisionFloor r+phaseFloor n,(r+num 6*K)+binaryLength D,r⟩

/-- One computed schedule meets the point-name and gauge comparison
requirements without leaving a synchronization premise. -/
theorem paid (N d H E j : PTm n) :
    let S := schedule N d H E j
    let t := comparisonClock d S.cutoff E
    Γ ⊢[PRAAx]
      TerminalVacuumJacobiNormalizedCofinal.ready S.phase S.radial S.phase S.radial S.coefficient N d
        S.cutoff S.originIndex E ⋏
      TerminalVacuumJacobiNormalizedGaugeCofinal.ready S.phase S.radial S.phase S.radial S.coefficient N d H
        S.cutoff S.originIndex E ⋏
      le (phasePrecisionFloor t) S.phase ⋏ le t S.radial ⋏
      le (phasePrecisionFloor j) S.phase ⋏ le j S.radial ⋏ le j S.coefficient := by
  intro S t
  let O := TerminalVacuumJacobiNormalizedCofinal.cost d*E
  let G := TerminalVacuumJacobiNormalizedGaugeCofinal.cost d*E
  let r := S.coefficient
  let c := numerator d r
  let e := denominator r
  let K := S.cutoff
  let L := S.originIndex
  let W := gaussianClock c e L
  let U := two*c*(succ L*succ L)
  let V := two*c*(K*K)
  have hQ : Γ ⊢[PRAAx] le r S.radial := le_trans (le_add_right _ _) (le_add_right _ _)
  have hP : Γ ⊢[PRAAx] le (phasePrecisionFloor r) S.phase := le_add_right _ _
  have phase_at (i : PTm n) (h : Γ ⊢[PRAAx] le i r) : Γ ⊢[PRAAx] le (phasePrecisionFloor i) S.phase :=
    le_trans (add_le_add_right _ h) hP
  have charge : Γ ⊢[PRAAx] le ((W+U)+V) (unit S.radial) :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone (le_add_left _ _))
  have base (F : PTm n)
      (h : Γ ⊢[PRAAx] le (TerminalVacuumJacobiFullCofinal.clock one d F) r)
      (cut : Γ ⊢[PRAAx] le (TerminalVacuumJacobiCofinal.head F) L) :
      Γ ⊢[PRAAx] TerminalVacuumJacobiFullCofinal.ready S.phase S.radial r one d (succ L) F :=
    .andI (le_trans cut (le_succ_self _)) (.andI (phase_at _ h) (.andI (le_trans h hQ)
      (.andI h (le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) charge))))
  have origClock : Γ ⊢[PRAAx] le (TerminalVacuumJacobiFullCofinal.clock N d O) r :=
    le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) (le_add_right _ _)
  have chartClock : Γ ⊢[PRAAx] le (TerminalVacuumJacobiGaugeCofinal.clock N d H G) r :=
    le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) (le_add_right _ _)
  have origBase : Γ ⊢[PRAAx] le (TerminalVacuumJacobiFullCofinal.clock one d O) r :=
    le_trans (le_trans (le_add_right _ _) (le_add_left _ _)) (le_add_right _ _)
  have chartBase : Γ ⊢[PRAAx] le (TerminalVacuumJacobiFullCofinal.clock one d G) r :=
    le_trans (le_trans (le_add_left _ _) (le_add_left _ _)) (le_add_right _ _)
  have origRows : Γ ⊢[PRAAx] TerminalVacuumJacobiFullCofinal.ready S.phase S.radial r N d K O :=
    .andI (le_add_right _ _) (.andI (phase_at _ origClock) (.andI (le_trans origClock hQ)
      (.andI origClock (le_trans (le_add_left _ _) charge))))
  have chartRows : Γ ⊢[PRAAx] TerminalVacuumJacobiGaugeCofinal.ready S.phase S.radial r N d H K G :=
    .andI (le_add_left _ _) (.andI (phase_at _ chartClock) (.andI (le_trans chartClock hQ)
      (.andI chartClock (le_trans (le_add_left _ _) (le_add_right _ _)))))
  have pg : Γ ⊢[PRAAx] le (phaseFloor n) S.phase := le_add_left _ _
  have qg : Γ ⊢[PRAAx] le W (unit S.radial) := le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) charge
  have cmp : Γ ⊢[PRAAx] le t r := le_trans (le_add_right _ _) (le_add_left _ _)
  have hj : Γ ⊢[PRAAx] le j r := le_trans (le_add_left _ _) (le_add_left _ _)
  exact .andI (.andI origRows (.andI (base O origBase (le_add_right _ _)) (.andI pg qg)))
    (.andI (.andI chartRows (.andI (base G chartBase (le_add_left _ _)) (.andI pg qg)))
      (.andI (phase_at _ cmp) (.andI (le_trans cmp hQ)
        (.andI (phase_at _ hj) (.andI (le_trans hj hQ) hj)))))

#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeIdentificationSchedule

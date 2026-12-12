import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizedGaugeCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiClockOrder

/-! A computed cofinal schedule for origin-normalized values of the
same damped Fourier chart as the native derivative. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeValueSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRootScheduleOrder (binary_length_mono)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiDerivativeSnapshot (radialCap)
open TerminalVacuumJacobiGaugeCofinal (head clock rowBudget)
open TerminalVacuumJacobiGaugeSnapshot (sampleBudget)
open TerminalVacuumJacobiNormalizedGaugeCofinal (cost ready)
open TerminalVacuumJacobiGaugeNormalized (holomorphicValue)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)
open TerminalVacuumJacobiSnapshotWindow (limit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def cutoff (d E : PTm n) := head (cost d*E)
def originCutoff (d E : PTm n) := TerminalVacuumJacobiCofinal.head (cost d*E)

def coefficient (N d H E : PTm n) :=
  clock N d H (cost d*E)+TerminalVacuumJacobiFullCofinal.clock one d (cost d*E)

def phase (N d H E : PTm n) := phasePrecisionFloor (coefficient N d H E)+phaseFloor n

def gaussian (N d H E : PTm n) :=
  let r := coefficient N d H E
  let K := cutoff d E
  let L := originCutoff d E
  let G := gaussianClock (numerator d r) (denominator r) L
  let W := two*numerator d r*(succ L*succ L)
  (r+num 6*K)+binaryLength (G+W)

def observation (N d H E : PTm n) (a b : ZT n) :=
  let p := phase N d H E
  let q := gaussian N d H E
  let r := coefficient N d H E
  holomorphicValue p q p q N (numerator d r) (denominator r) H (cutoff d E) (originCutoff d E) a b

theorem paid (N d H E : PTm n) :
    let p := phase N d H E
    let q := gaussian N d H E
    Γ ⊢[PRAAx] ready p q p q (coefficient N d H E) N d H (cutoff d E) (originCutoff d E) E := by
  intro p q
  let F := cost d*E
  let r := coefficient N d H E
  let K := cutoff d E
  let L := originCutoff d E
  let G := gaussianClock (numerator d r) (denominator r) L
  let W := two*numerator d r*(succ L*succ L)
  have hG : Γ ⊢[PRAAx] le (G+W) (unit q) :=
    le_trans (binary_length_correct (G+W)).andE₁ (unit_monotone (le_add_left _ _))
  have rQ : Γ ⊢[PRAAx] le r q := le_trans (le_add_right _ _) (le_add_right _ _)
  have pR : Γ ⊢[PRAAx] le (phasePrecisionFloor r) p := le_add_right _ _
  have phasePaid (T : PTm n) (h : Γ ⊢[PRAAx] le T r) : Γ ⊢[PRAAx] le (phasePrecisionFloor T) p :=
    le_trans (add_le_add_right _ h) pR
  have r₁ : Γ ⊢[PRAAx] le (clock N d H F) r := le_add_right _ _
  have r₂ : Γ ⊢[PRAAx] le (TerminalVacuumJacobiFullCofinal.clock one d F) r := le_add_left _ _
  have rows : Γ ⊢[PRAAx] TerminalVacuumJacobiGaugeCofinal.ready p q r N d H K F :=
    .andI (le_refl K) (.andI (phasePaid _ r₁) (.andI (le_trans r₁ rQ)
      (.andI r₁ (le_trans (le_add_left _ _) (le_add_right _ _)))))
  have base : Γ ⊢[PRAAx] TerminalVacuumJacobiFullCofinal.ready p q r one d (succ L) F :=
    .andI (le_succ_self L) (.andI (phasePaid _ r₂) (.andI (le_trans r₂ rQ)
      (.andI r₂ (le_trans (le_add_left _ _) hG))))
  exact .andI rows (.andI base (.andI (le_add_left _ _) (le_trans (le_add_right _ _) hG)))

private theorem row_mono (N d H K L : PTm n) (h : Γ ⊢[PRAAx] le K L) :
    Γ ⊢[PRAAx] le (rowBudget N K H d) (rowBudget N L H d) := by
  have s : Γ ⊢[PRAAx] le (limit N K) (limit N L) := mul_le_mul_left _ (add_le_add_right _ h)
  unfold rowBudget sampleBudget radialCap
  ipra_le 32*𝔞(C)*(𝔞 d+4)*sl (Common.mul_le_mul s s)

private theorem raw_ready_mono (p q r N d H K E F : PTm n) (h : Γ ⊢[PRAAx] le E F)
    (ready : Γ ⊢[PRAAx] TerminalVacuumJacobiGaugeCofinal.ready p q r N d H K F) :
    Γ ⊢[PRAAx] TerminalVacuumJacobiGaugeCofinal.ready p q r N d H K E := by
  have cuts : Γ ⊢[PRAAx] le (head E) (head F) :=
    add_le_add_left _ (binary_length_mono (mul_le_mul_left _ h))
  have cost := Common.mul_le_mul (Common.mul_le_mul cuts (row_mono N d H _ _ cuts)) h
  have time : Γ ⊢[PRAAx] le (clock N d H E) (clock N d H F) := binary_length_mono cost
  ipra_obtain ⟨hK,hp,hq,hr,hour⟩ := ready
  exact .andI (le_trans cuts hK)
    (.andI (le_trans (add_le_add_right _ time) hp) (.andI (le_trans time hq) (.andI (le_trans time hr) hour)))

theorem ready_mono (p q g t r N d H K L E F : PTm n) (h : Γ ⊢[PRAAx] le E F)
    (paid : Γ ⊢[PRAAx] ready p q g t r N d H K L F) :
    Γ ⊢[PRAAx] ready p q g t r N d H K L E := by
  have pay := mul_le_mul_left (cost d) h
  ipra_obtain ⟨rows,base,phase,gauss⟩ := paid
  exact .andI (raw_ready_mono p q r N d H K _ _ pay rows)
    (.andI (TerminalVacuumJacobiClockOrder.ready_mono g t r one d (succ L) _ _ pay base) (.andI phase gauss))

/-- The explicitly clocked origin-normalized chart values are Cauchy
with the requested reciprocal accuracy. -/
theorem observations_close (N d H E F A : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hA : Γ ⊢[PRAAx] le one A) (hE : Γ ⊢[PRAAx] le A E) (hF : Γ ⊢[PRAAx] le A F) :
    Γ ⊢[PRAAx] distanceBounded (observation N d H E a b) (observation N d H F a b) one A :=
  TerminalVacuumJacobiNormalizedGaugeCofinal.cofinal _ _ _ _ _ _ _ _ _ _ N d H _ _ _ _ A zero
    a b hN hd hA
    (ready_mono _ _ _ _ _ N d H _ _ A E hE (paid N d H E))
    (ready_mono _ _ _ _ _ N d H _ _ A F hF (paid N d H F))

#print axioms paid
#print axioms observations_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeValueSchedule

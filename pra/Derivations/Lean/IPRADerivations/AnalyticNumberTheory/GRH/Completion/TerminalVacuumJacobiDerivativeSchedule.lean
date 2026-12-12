import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizedDerivativeCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiClockOrder

/-! A computed cofinal schedule for the native origin-normalized
derivative. Restricting the requested accuracy retains the actual
observations in both the first-moment series and the origin. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDerivativeSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRootScheduleOrder (binary_length_mono)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiDerivativeSnapshot (rowBudget radialCap frequencyCap)
open TerminalVacuumJacobiDerivativeCofinal (head clock)
open TerminalVacuumJacobiDerivativeTail (derivativeCap)
open TerminalVacuumJacobiGaugeSnapshot (sampleBudget)
open TerminalVacuumJacobiNormalizedDerivativeCofinal (cost derivative ready)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)
open TerminalVacuumJacobiSnapshotWindow (limit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def cutoff (d B E : PTm n) := head B (cost d B*E)
def originCutoff (d B E : PTm n) := TerminalVacuumJacobiCofinal.head (cost d B*E)

def coefficient (N d H B E : PTm n) :=
  clock N d H B (cost d B*E)+TerminalVacuumJacobiFullCofinal.clock one d (cost d B*E)

def phase (N d H B E : PTm n) := phasePrecisionFloor (coefficient N d H B E)+phaseFloor n

def gaussian (N d H B E : PTm n) :=
  let r := coefficient N d H B E
  let K := cutoff d B E
  let L := originCutoff d B E
  let G := gaussianClock (numerator d r) (denominator r) L
  let W := two*numerator d r*(succ L*succ L)
  (r+num 6*K)+binaryLength (G+W)

def observation (N d H B E : PTm n) (a b : ZT n) :=
  let p := phase N d H B E
  let q := gaussian N d H B E
  derivative p q p q (coefficient N d H B E) N d H (cutoff d B E) (originCutoff d B E) a b

theorem paid (N d H B E : PTm n) :
    let p := phase N d H B E
    let q := gaussian N d H B E
    Γ ⊢[PRAAx] ready p q p q (coefficient N d H B E) N d H B (cutoff d B E) (originCutoff d B E) E := by
  intro p q
  let F := cost d B*E
  let r := coefficient N d H B E
  let K := cutoff d B E
  let L := originCutoff d B E
  let G := gaussianClock (numerator d r) (denominator r) L
  let W := two*numerator d r*(succ L*succ L)
  have hG : Γ ⊢[PRAAx] le (G+W) (unit q) :=
    le_trans (binary_length_correct (G+W)).andE₁ (unit_monotone (le_add_left _ _))
  have rQ : Γ ⊢[PRAAx] le r q := le_trans (le_add_right _ _) (le_add_right _ _)
  have pR : Γ ⊢[PRAAx] le (phasePrecisionFloor r) p := le_add_right _ _
  have phasePaid (T : PTm n) (h : Γ ⊢[PRAAx] le T r) : Γ ⊢[PRAAx] le (phasePrecisionFloor T) p :=
    le_trans (add_le_add_right _ h) pR
  have r₁ : Γ ⊢[PRAAx] le (clock N d H B F) r := le_add_right _ _
  have r₂ : Γ ⊢[PRAAx] le (TerminalVacuumJacobiFullCofinal.clock one d F) r := le_add_left _ _
  have rows : Γ ⊢[PRAAx] TerminalVacuumJacobiDerivativeCofinal.ready p q r N d H B K F :=
    .andI (le_refl K) (.andI (phasePaid _ r₁) (.andI (le_trans r₁ rQ)
      (.andI r₁ (le_trans (le_add_left _ _) (le_add_right _ _)))))
  have base : Γ ⊢[PRAAx] TerminalVacuumJacobiFullCofinal.ready p q r one d (succ L) F :=
    .andI (le_succ_self L) (.andI (phasePaid _ r₂) (.andI (le_trans r₂ rQ)
      (.andI r₂ (le_trans (le_add_left _ _) hG))))
  exact .andI rows (.andI base (.andI (le_add_left _ _) (le_trans (le_add_right _ _) hG)))

private theorem row_mono (N d H B K L : PTm n) (h : Γ ⊢[PRAAx] le K L) :
    Γ ⊢[PRAAx] le (rowBudget N K H B d) (rowBudget N L H B d) := by
  have f : Γ ⊢[PRAAx] le (frequencyCap B K) (frequencyCap B L) := by
    unfold frequencyCap
    ipra_le 2*sl h
  have s : Γ ⊢[PRAAx] le (limit N K) (limit N L) := mul_le_mul_left _ (add_le_add_right _ h)
  have u : Γ ⊢[PRAAx] le (sampleBudget (radialCap N K H) d) (sampleBudget (radialCap N L H) d) := by
    unfold sampleBudget radialCap
    ipra_le 16*𝔞(C)*(𝔞 d+4)*sl (Common.mul_le_mul s s)
  exact mul_le_mul_left two (Common.mul_le_mul f (add_le_add_right _ (mul_le_mul_left _ u)))

private theorem raw_ready_mono (p q r N d H B K E F : PTm n) (h : Γ ⊢[PRAAx] le E F)
    (ready : Γ ⊢[PRAAx] TerminalVacuumJacobiDerivativeCofinal.ready p q r N d H B K F) :
    Γ ⊢[PRAAx] TerminalVacuumJacobiDerivativeCofinal.ready p q r N d H B K E := by
  have cuts : Γ ⊢[PRAAx] le (head B E) (head B F) :=
    add_le_add_left _ (binary_length_mono (mul_le_mul_left _ h))
  have cost := Common.mul_le_mul (Common.mul_le_mul cuts (row_mono N d H B _ _ cuts)) h
  have time : Γ ⊢[PRAAx] le (clock N d H B E) (clock N d H B F) := binary_length_mono cost
  ipra_obtain ⟨hK,hp,hq,hr,hour⟩ := ready
  exact .andI (le_trans cuts hK)
    (.andI (le_trans (add_le_add_right _ time) hp) (.andI (le_trans time hq) (.andI (le_trans time hr) hour)))

theorem ready_mono (p q g t r N d H B K L E F : PTm n) (h : Γ ⊢[PRAAx] le E F)
    (paid : Γ ⊢[PRAAx] ready p q g t r N d H B K L F) :
    Γ ⊢[PRAAx] ready p q g t r N d H B K L E := by
  have pay := mul_le_mul_left (cost d B) h
  ipra_obtain ⟨rows,base,phase,gauss⟩ := paid
  exact .andI (raw_ready_mono p q r N d H B K _ _ pay rows)
    (.andI (TerminalVacuumJacobiClockOrder.ready_mono g t r one d (succ L) _ _ pay base) (.andI phase gauss))

/-- The explicitly clocked original derivative observations are Cauchy
with the requested reciprocal accuracy. -/
theorem observations_close (N d H B E F A : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hA : Γ ⊢[PRAAx] le one A) (hE : Γ ⊢[PRAAx] le A E) (hF : Γ ⊢[PRAAx] le A F) :
    Γ ⊢[PRAAx] distanceBounded (observation N d H B E a b) (observation N d H B F a b) one A :=
  TerminalVacuumJacobiNormalizedDerivativeCofinal.cofinal _ _ _ _ _ _ _ _ _ _ N d H B _ _ _ _ A zero
    a b hN hd band hA
    (ready_mono _ _ _ _ _ N d H B _ _ A E hE (paid N d H B E))
    (ready_mono _ _ _ _ _ N d H B _ _ A F hF (paid N d H B F))

#print axioms paid
#print axioms observations_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDerivativeSchedule

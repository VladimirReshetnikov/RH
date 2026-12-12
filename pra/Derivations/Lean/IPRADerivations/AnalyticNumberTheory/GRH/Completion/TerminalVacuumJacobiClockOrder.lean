import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizedCofinal
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder

/-! Any window paid for a finer requested error also pays the checks
at an earlier accuracy. The actual coefficient, phase clock and cutoff
are retained when the guards are restricted. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiClockOrder

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianRootScheduleOrder (binary_length_mono)
open TerminalVacuumJacobiCofinal (head head_mono)
open TerminalVacuumJacobiFullCofinal (clock)
open TerminalVacuumJacobiNormalizedCofinal (cost)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem row_mono (N d K L : PTm n) (h : Γ ⊢[PRAAx] le K L) :
    Γ ⊢[PRAAx] le (TerminalVacuumJacobiSnapshotWindow.rowBudget N K d)
      (TerminalVacuumJacobiSnapshotWindow.rowBudget N L d) := by
  let A := TerminalVacuumJacobiSnapshotWindow.limit N K
  let B := TerminalVacuumJacobiSnapshotWindow.limit N L
  have ab : Γ ⊢[PRAAx] le A B := mul_le_mul_left _ (add_le_add_right _ h)
  have sq := Common.mul_le_mul ab ab
  change Γ ⊢[PRAAx] le (two*(pw (num 3) (num 8)*(num 16*(d+num 4)*(A*A)+num 14)))
    (two*(pw (num 3) (num 8)*(num 16*(d+num 4)*(B*B)+num 14)))
  ipra_le 32*𝔞(pw (num 3) (num 8))*(𝔞 d+4)*sl sq

theorem clock_mono (N d E F : PTm n) (h : Γ ⊢[PRAAx] le E F) :
    Γ ⊢[PRAAx] le (clock N d E) (clock N d F) := by
  have ab := head_mono E F h
  have obs := mul_le_mul_right TerminalVacuumJacobiObservationRate.rowBudget ab
  have scale := Common.mul_le_mul ab (row_mono N d (head E) (head F) ab)
  exact binary_length_mono (Common.mul_le_mul (Common.add_le_add obs scale) h)

/-- A finer scheduled raw observation meets the weaker accuracy budget. -/
theorem ready_mono (p q r N d K E F : PTm n) (h : Γ ⊢[PRAAx] le E F)
    (paid : Γ ⊢[PRAAx] TerminalVacuumJacobiFullCofinal.ready p q r N d K F) :
    Γ ⊢[PRAAx] TerminalVacuumJacobiFullCofinal.ready p q r N d K E := by
  have time := clock_mono N d E F h
  have phase : Γ ⊢[PRAAx] le (phasePrecisionFloor (clock N d E)) (phasePrecisionFloor (clock N d F)) :=
    add_le_add_right _ time
  ipra_obtain ⟨hK,hp,hq,hr,hour⟩ := paid
  exact .andI (le_trans (head_mono E F h) hK)
    (.andI (le_trans phase hp) (.andI (le_trans time hq) (.andI (le_trans time hr) hour)))

/-- Restrict the requested accuracy on the complete original quotient,
at both the numerator and the independently sampled origin. -/
theorem normalized_ready_mono (p q g t r N d K L E F : PTm n) (h : Γ ⊢[PRAAx] le E F)
    (paid : Γ ⊢[PRAAx] TerminalVacuumJacobiNormalizedCofinal.ready p q g t r N d K L F) :
    Γ ⊢[PRAAx] TerminalVacuumJacobiNormalizedCofinal.ready p q g t r N d K L E := by
  have budget := mul_le_mul_left (cost d) h
  ipra_obtain ⟨hNum,hOrig,hp,hour⟩ := paid
  exact .andI (ready_mono p q r N d K _ _ budget hNum)
    (.andI (ready_mono g t r one d (succ L) _ _ budget hOrig) (.andI hp hour))

#print axioms normalized_ready_mono

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiClockOrder

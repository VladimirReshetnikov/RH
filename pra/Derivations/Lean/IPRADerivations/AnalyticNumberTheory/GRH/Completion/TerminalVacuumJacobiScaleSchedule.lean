import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiJointQuotientSchedule

/-! Clocks for the refined representation of a chart point also pay
the original representation, with a shared native observation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiScaleSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianRootScheduleOrder (binary_length_mono)
open TerminalVacuumJacobiDerivativeSnapshot (radialCap frequencyCap)
open TerminalVacuumJacobiGaugeSnapshot (sampleBudget)
open TerminalVacuumJacobiSnapshotWindow (limit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem sample_mono (N N' H H' K d : PTm n)
    (hn : Γ ⊢[PRAAx] le N N') (hh : Γ ⊢[PRAAx] le H H') :
    Γ ⊢[PRAAx] le (sampleBudget (radialCap N K H) d) (sampleBudget (radialCap N' K H') d) := by
  have w : Γ ⊢[PRAAx] le (limit N K) (limit N' K) := by
    unfold limit
    ipra_le 2*(𝔞 K+3)*sl hn
  have a := Common.mul_le_mul w w
  have b := Common.mul_le_mul hh hh
  unfold sampleBudget radialCap
  ipra_le 16*𝔞(C)*(𝔞 d+4)*sl a+64*𝔞(C)*(𝔞 d+4)*sl b

private theorem clock_value (N N' H H' d E : PTm n)
    (hn : Γ ⊢[PRAAx] le N N') (hh : Γ ⊢[PRAAx] le H H') :
    Γ ⊢[PRAAx] le (TerminalVacuumJacobiGaugeCofinal.clock N d H E)
      (TerminalVacuumJacobiGaugeCofinal.clock N' d H' E) := by
  let J := TerminalVacuumJacobiGaugeCofinal.head E
  have rows := sample_mono N N' H H' J d hn hh
  exact binary_length_mono (mul_le_mul_right E (mul_le_mul_left J (mul_le_mul_left two rows)))

private theorem clock_derivative (N N' H H' d B E : PTm n)
    (hn : Γ ⊢[PRAAx] le N N') (hh : Γ ⊢[PRAAx] le H H') :
    Γ ⊢[PRAAx] le (TerminalVacuumJacobiDerivativeCofinal.clock N d H B E)
      (TerminalVacuumJacobiDerivativeCofinal.clock N' d H' B E) := by
  let J := TerminalVacuumJacobiDerivativeCofinal.head B E
  have s := sample_mono N N' H H' J d hn hh
  have rows := mul_le_mul_left two
    (mul_le_mul_left (frequencyCap B J) (add_le_add_right (num 4*C) (mul_le_mul_left (num 4) s)))
  exact binary_length_mono (mul_le_mul_right E (mul_le_mul_left J rows))

/-- The shared clock computed in a larger chart also pays the smaller
chart's value observation while keeping all original samples fixed. -/
theorem value_ready (p q g k r N N' d H H' L K E : PTm n)
    (hn : Γ ⊢[PRAAx] le N N') (hh : Γ ⊢[PRAAx] le H H')
    (ready : Γ ⊢[PRAAx] TerminalVacuumJacobiNormalizedGaugeCofinal.ready p q g k r N' d H' K L E) :
    Γ ⊢[PRAAx] TerminalVacuumJacobiNormalizedGaugeCofinal.ready p q g k r N d H K L E := by
  let F := TerminalVacuumJacobiNormalizedGaugeCofinal.cost d*E
  have hour := clock_value N N' H H' d F hn hh
  ipra_obtain ⟨rows,origin⟩ := ready
  ipra_obtain ⟨cut,phase,radial,coefficient,tail⟩ := rows
  exact .andI (.andI cut (.andI (le_trans (add_le_add_right _ hour) phase)
    (.andI (le_trans hour radial) (.andI (le_trans hour coefficient) tail)))) origin

/-- The same shared clock also pays the smaller chart's actual
derivative observation. -/
theorem derivative_ready (p q g k r N N' d H H' B L K E : PTm n)
    (hn : Γ ⊢[PRAAx] le N N') (hh : Γ ⊢[PRAAx] le H H')
    (ready : Γ ⊢[PRAAx] TerminalVacuumJacobiNormalizedDerivativeCofinal.ready p q g k r N' d H' B K L E) :
    Γ ⊢[PRAAx] TerminalVacuumJacobiNormalizedDerivativeCofinal.ready p q g k r N d H B K L E := by
  let F := TerminalVacuumJacobiNormalizedDerivativeCofinal.cost d B*E
  have hour := clock_derivative N N' H H' d B F hn hh
  ipra_obtain ⟨rows,origin⟩ := ready
  ipra_obtain ⟨cut,phase,radial,coefficient,tail⟩ := rows
  exact .andI (.andI cut (.andI (le_trans (add_le_add_right _ hour) phase)
    (.andI (le_trans hour radial) (.andI (le_trans hour coefficient) tail)))) origin

#print axioms value_ready
#print axioms derivative_ready

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiScaleSchedule

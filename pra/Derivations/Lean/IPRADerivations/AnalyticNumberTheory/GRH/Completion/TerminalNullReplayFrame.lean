import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayRun
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayShear

/-! At every prefix the replayed matrix reduces cell by cell to the original null frame. The pivot choices are always made over the field. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack
  (packResidueVector subst_packResidueVector pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix subst_fixedCarryShearPrefix)
open HeckeColengthPivotMatrix (pivotMatrix subst_pivotMatrix)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem replay_next_frame (p F S H A h m B k g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hh : Γ ⊢[PRAAx] le one h)
    (same : Γ ⊢[PRAAx] sameFrame p F g (fstT (run p F S A h m B k)) h) :
    Γ ⊢[PRAAx] sameFrame p F (replayStep p F S H A h m B k g) (fstT (run p F S A h m B (succ k))) h := by
  ipra_rw [scheduled_run] using [subst_sameFrame]
  unfold sameFrame sameRow
  ipra_enter [hi,hj] with [hp,hF,hh,same] using [Fermat.subst_prime,subst_fieldCell,subst_replayStep,
    subst_shear,subst_packet,subst_tensor,subst_scheduleForm,subst_schedulePivot,subst_run,subst_sameFrame]
  refine .eqTrans ?_ (field_shear_at _ _ _ _ _ _ _ _ _ hp hF (schedule_pivot_lt _ _ _ _ _ _ _ _ hh) hi hj).eqSymm
  exact rows_same _ _ _ _ _ _ _ _ _ _ _ hp hF (schedule_pivot_lt _ _ _ _ _ _ _ _ hh) hi hj same

theorem replay_frame (p F S H A h m B k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] sameFrame p F (replay p F S H A h m B k) (fstT (run p F S A h m B k)) h := by
  ipra_binduct k using [subst_sameFrame,subst_replay,subst_run]
  · have start := (congrFst (run_zero (Γ := Γ) p F S A h m B)).eqTrans (fst_pair _ _)
    ipra_rw [replay_zero,start] using [subst_sameFrame]
    exact replay_start _ _ _ _ _ hp hF
  · ipra_step [ih] with [hp,hF,hh] using [Fermat.subst_prime,subst_sameFrame,subst_replay,subst_run]
    ipra_rw [replay_succ] using [subst_sameFrame]
    exact replay_next_frame _ _ _ _ _ _ _ _ _ _ hp hF hh ih

#print axioms replay_next_frame
#print axioms replay_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

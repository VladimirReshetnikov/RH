import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayRun
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayAction

/-! Every positive-height prefix has determinant one in the full lifted algebra and preserves the determinant of any square right operand. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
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

theorem replay_determinants (p F S H A h m B k X : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hh : Γ ⊢[PRAAx] le one h) :
    let g := replay p F S H A h m B k
    Γ ⊢[PRAAx] liftDet p F S H g h ≐ unit (liftPacket p F S H) ⋏
      liftDet p F S H (liftMatrix p F S H g X h h h) h ≐ liftDet p F S H X h := by
  dsimp only
  ipra_induct k using [subst_replay,subst_liftDet,subst_unit,subst_liftPacket,subst_liftMatrix]
  · ipra_rw [replay_zero] using [subst_liftDet,subst_liftMatrix]
    exact .andI (replay_det_start p F S H h hp hF) (replay_action_start p F S H X h hp hF)
  · ipra_step [ih] with [hp,hF,hh] using [Fermat.subst_prime,subst_replay,subst_liftDet,
      subst_unit,subst_liftPacket,subst_liftMatrix]
    ipra_scope i sh Δ shifting [p,F,S,H,A,h,m,B,X]
    let g := replay p' F' S' H' A' h' m' B' i
    let Y := scheduleMatrix p' F' S' A' h' m' B' i
    have r := schedule_pivot_lt p' F' S' A' h' m' B' i hh
    ipra_rw [replay_succ] using [subst_liftDet,subst_liftMatrix]
    exact .andI ((replay_det_step p' F' S' H' g Y h' _ hp hF r).eqTrans ih.andE₁)
      ((replay_action_step p' F' S' H' g Y X' h' _ hp hF r).eqTrans ih.andE₂)

#print axioms replay_determinants

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayActionEmpty

/-! Replacing the directions by their replay preserves the full packed
determinant of a substituted source block. Height zero is included. -/

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem site_block (t : Site n) (p F S H m J N h x s R : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] liftDet p F S H (block p F S H (t.replayedRows p F S H m J N h) x N m s R h) h ≐
      liftDet p F S H (block p F S H t.raw x N m s R h) h :=
  t.replay_product p F S H m J N h hp hF (input x N m s R h) hh

theorem block_empty (p F S H A B h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) (hz : Γ ⊢[PRAAx] zero ≐ h) :
    Γ ⊢[PRAAx] liftDet p F S H A h ≐ liftDet p F S H B h := by
  ipra_rw [hz.eqSymm] using [subst_liftDet]
  exact (replay_det_empty _ _ _ _ _ hp hF).eqTrans (replay_det_empty _ _ _ _ _ hp hF).eqSymm

#print axioms site_block
#print axioms block_empty

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

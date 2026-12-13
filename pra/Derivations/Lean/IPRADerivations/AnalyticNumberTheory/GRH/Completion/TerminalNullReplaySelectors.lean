import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransportSelectors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionMinor

/-! Every live selection sees exactly its original determinant when it uses the replayed direction matrix at its own height. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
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

theorem replay_selection_at (p F S H m J U M K A B E N r s h R : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (pos : Γ ⊢[PRAAx] le one h) (hh : Γ ⊢[PRAAx] le h N)
    (hr : Γ ⊢[PRAAx] selectorRange R h m) :
    let V := replayTable p F S H m J U M K A B E N r s
    Γ ⊢[PRAAx] liftDet p F S H (selectedDirections (entry V h) R h) h ≐
      liftDet p F S H (selectedDirections (entry U s) R h) h := by
  dsimp only
  ipra_rw [replay_table_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh] using [subst_selectedDirections,subst_liftDet]
  let x := siteAt U M K A B E r s
  exact selection_lift_preserved p F S H (x.replayAt p F S H m J N h) x.raw R h m hp hF hr
    (x.replay_action p F S H m J N h hp hF _ pos)

theorem replay_selectors (p F S H m J U M K A B E N r s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    let V := replayTable p F S H m J U M K A B E N r s
    Γ ⊢[PRAAx] selectorsPreserved p F S H V (entry U s) m N := by
  dsimp only
  unfold selectorsPreserved preservedAt
  ipra_enter [bounds,hr] with [hp,hF] using [Fermat.subst_prime,subst_replayTable,subst_entry,
    subst_liftDet,subst_selectedDirections,subst_selectorRange]
  exact replay_selection_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hp hF bounds.andE₁ bounds.andE₂ hr

#print axioms replay_selection_at
#print axioms replay_selectors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

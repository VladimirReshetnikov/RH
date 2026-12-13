import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceBlock

/-! Read the replay table at each column's height, including zero.
Neither the right operand nor the row labels change in the comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem block_congr (p F S H m N h x s R Y Z : PTm n) (e : Γ ⊢[PRAAx] Y ≐ Z) :
    Γ ⊢[PRAAx] liftDet p F S H (block p F S H Y x N m s R h) h ≐
      liftDet p F S H (block p F S H Z x N m s R h) h := by
  ipra_rw [e] using [subst_liftDet,subst_block]

theorem replayed_block (t : Site n) (p F S H m J N h x s R : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftDet p F S H (block p F S H (t.replayedRows p F S H m J N h) x N m s R h) h ≐
      liftDet p F S H (block p F S H t.raw x N m s R h) h := by
  ipra_cases (lt_or_eq_of_le (zero_le h)) as [pos,empty] with [hp,hF]
  · exact site_block t p F S H m J N h x s R hp hF pos
  · exact block_empty p F S H _ _ h hp hF empty

theorem table_block (p F S H m J U M K A B E N r s h x R : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hh : Γ ⊢[PRAAx] le h N) :
    let W := replayTable p F S H m J U M K A B E N r s
    Γ ⊢[PRAAx] liftDet p F S H (block p F S H (entry W h) x N m s R h) h ≐
      liftDet p F S H (block p F S H (entry U s) x N m s R h) h :=
  (block_congr p F S H m N h x s R _ _
    (replay_table_at p F S H m J U M K A B E N r s h hh)).eqTrans
    (replayed_block (siteAt U M K A B E r s) p F S H m J N h x s R hp hF)

#print axioms block_congr
#print axioms replayed_block
#print axioms table_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

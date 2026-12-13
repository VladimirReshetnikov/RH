import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceTable

/-! A single packed family gives the same replayed table to every
occurrence of a site in the filling. -/

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open private replayBody from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayTable

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tablesBody : PTm 2 :=
  sequence replayBody (succ (fstT (var 1))) (pairT (var 0) (sndT (var 1)))

def tables (p F S H m J U M K A B E N r Q : PTm n) :=
  sequence tablesBody Q (pairT N (pairT H (networkData p F S m J U M K A B E N r)))
ipra_subst tables [subst_networkData]

theorem tables_at (p F S H m J U M K A B E N r Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (tables p F S H m J U M K A B E N r Q) s ≐
      replayTable p F S H m J U M K A B E N r s := by
  refine (sequence_decode tablesBody hs).eqTrans ?_
  unfold replayTable
  ipra_eval [tablesBody,subst_sequence,subst_pairT]

theorem tables_block (p F S H m J U M K A B E N r Q s h x R : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] le h N) :
    let W := tables p F S H m J U M K A B E N r Q
    Γ ⊢[PRAAx] liftDet p F S H (block p F S H (cell W s h) x N m s R h) h ≐
      liftDet p F S H (block p F S H (entry U s) x N m s R h) h :=
  (block_congr p F S H m N h x s R _ _
    (entry_congr (tables_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs) (.eqRefl h))).eqTrans
    (table_block p F S H m J U M K A B E N r s h x R hp hF hh)

#print axioms tables_at
#print axioms tables_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

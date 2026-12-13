import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionDot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsGrid

/-! Contract the at-site source variables against a rectangular table
of directions. The right matrix uses the actual sequence of row labels,
including repetitions. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open MinorSubst (address subst_address)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inputBody : PTm 3 :=
  let u := fstT (var 2)
  let v := sndT (var 2)
  entry (fstT u) (address (fstT (sndT u)) (sndT (sndT u)) (fstT v)
    (entry (sndT v) (var 1)) (var 0))

def input (x N m s R h : PTm n) :=
  table inputBody m h (pairT (pairT x (pairT N m)) (pairT s R))
ipra_subst input [subst_table]

theorem input_at (x N m s R h a j : PTm n) (ha : Γ ⊢[PRAAx] lt a m) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (input x N m s R h) a j ≐ entry x (address N m s (entry R j) a) := by
  refine (table_lookup inputBody m h _ a j ha hj).eqTrans ?_
  ipra_eval [inputBody,subst_entry,subst_address]

theorem input_site (x Q N m s R h a j : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hb : Γ ⊢[PRAAx] lt (entry R j) N)
    (ha : Γ ⊢[PRAAx] lt a m) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (input x N m s R h) a j ≐ cell (entry (MinorSubst.sites x Q N m) s) (entry R j) a :=
  (input_at _ _ _ _ _ _ _ _ ha hj).eqTrans (MinorSubst.sites_cell _ _ _ _ _ _ _ hs hb ha).eqSymm

def block (p F S H Y x N m s R h : PTm n) :=
  liftMatrix p F S H Y (input x N m s R h) h m h
ipra_subst block

#print axioms input_at
#print axioms input_site

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

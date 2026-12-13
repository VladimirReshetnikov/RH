import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceColumn

/-! The ordinary filling and raw source minor product use the same
packet. The folding order follows the columns in the given diagram. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fillingData (p F S H w T : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H)) (pairT w T)
ipra_subst fillingData

def fillingBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  column (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)) (fstT b)
    (entry (sndT b) (var 0))

def filling (p F S H w T d : PTm n) := liftedProduct fillingBody p F S H d (fillingData p F S H w T)
ipra_subst filling

theorem filling_body_at (p F S H w T j : PTm n) :
    Γ ⊢[PRAAx] inst2 fillingBody j (fillingData p F S H w T) ≐ column p F S H w (entry T j) := by
  ipra_eval [fillingBody,fillingData,subst_column,subst_entry]

def rawData (p F S H U x N m T V : PTm n) :=
  pairT (fillingData p F S H U x) (pairT (pairT N m) (pairT T V))
ipra_subst rawData

def rawBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  minor (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT b) (sndT b) (fstT c) (sndT c) (entry (fstT d) (var 0)) (entry (sndT d) (var 0))

def rawProduct (p F S H U x N m T V d : PTm n) :=
  liftedProduct rawBody p F S H d (rawData p F S H U x N m T V)
ipra_subst rawProduct

theorem raw_body_at (p F S H U x N m T V j : PTm n) :
    Γ ⊢[PRAAx] inst2 rawBody j (rawData p F S H U x N m T V) ≐
      minor p F S H U x N m (entry T j) (entry V j) := by
  ipra_eval [rawBody,rawData,fillingData,subst_minor,subst_entry]

#print axioms filling_body_at
#print axioms raw_body_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

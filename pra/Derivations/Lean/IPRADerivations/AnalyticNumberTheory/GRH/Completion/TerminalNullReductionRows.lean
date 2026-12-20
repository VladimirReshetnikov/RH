import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionTable

/-! Read the projected coordinate of a tabulated retained product. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1) (H v : PTm 1)

def retainedRows := sequence (a.retainedBody H v) a.Q (var 0 : PTm 1)

theorem retained_rows_at (s : PTm 1) (hs : Γ ⊢[PRAAx] lt s a.Q) :
    Γ ⊢[PRAAx] entry (a.retainedRows H v) s ≐ a.retainedAt H s (digit a.fullBase v s) := by
  have h := sequence_decode (a.retainedBody H v) (x := var 0) hs
  rw [a.retained_body_at] at h
  exact h

theorem projected_retained (b l : PTm 1) (hp : Γ ⊢[PRAAx] prime a.p)
    (hl : Γ ⊢[PRAAx] lt l a.degree) :
    Γ ⊢[PRAAx] rem (projectedSum a.p a.degree a.S H a.Q (a.commonFactor H b)
      (a.retainedRows H v) l) (pw a.p (succ H)) ≐
      entry (liftMul a.p a.degree a.S H (a.commonFactor H b) (a.retainedProduct H v)) l :=
  (projected_product _ _ _ _ _ _ _ _ hp (a.positive hp) hl).eqTrans (entry_congr
    (HeckeColengthResidueAlgebra.product_congr _ _ _ (.eqRefl _) (band_sequence _ _ _ _ _ _ _))
    (.eqRefl _))

#print axioms retained_rows_at
#print axioms projected_retained

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

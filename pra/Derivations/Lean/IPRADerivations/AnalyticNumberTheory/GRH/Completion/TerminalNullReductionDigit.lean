import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleDigitOrder

/-! The signed row at a site reproduces the corresponding coordinate of the actual retained polynomial evaluation. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (H v t : PTm 1) (fit : a.fullFits v ∈ theory M x)

include hp fit ok

theorem site_digit_agrees (s : PTm 1) (hs : lt s a.Q ∈ theory M x) :
    qAgrees a.p (succ H)
      (visibleNat (entry (a.retainedAt H s (digit a.fullBase v s)) (digit a.degree t s)))
      (GaussianRationalFubini.row (a.markedCell H) s a.base (pairT v (pairT t (var 0)))) ∈
      theory M x := by
  have hv := of_derivation (ipra_uses [fit, hs])
    (retained_digit a.Q a.fullBase a.records v s Prf.hyp0 Prf.hyp1)
  have eq := a.retained_at_site hp ok H s _ hs hv
  have ctx := ipra_uses [hp, eq, a.site_sum_agrees hp H v t fit s hs]
  apply of_derivation ctx
  have hd := tuple_digit_bound a.degree t s (a.positive (item ctx 0))
  have h := (entry_congr (item ctx 1) (.eqRefl _)).eqTrans (a.site_total_at H s v t hd)
  exact q_agree_trans (item ctx 0) (visible_remainder _ _ _ _ (item ctx 0) h) (item ctx 2)

#print axioms site_digit_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

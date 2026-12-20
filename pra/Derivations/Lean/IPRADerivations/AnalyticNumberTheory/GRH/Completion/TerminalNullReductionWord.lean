import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionRows

/-! Multiply the site congruences along a fixed coordinate word.
The factors are integral because they represent natural numbers. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFubini (rowSumBody row_sum_at)
open GaussianRationalTupleExpansion (rowProduct)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (H v t : PTm 1) (fit : a.fullFits v ∈ theory M x)

include hp ok fit

theorem word_weight_agrees :
    qAgrees a.p (succ H) (visibleNat (wordWeight a.degree (a.retainedRows H v) a.Q t))
      (rowProduct (a.markedCell H) a.base a.Q (pairT v (pairT t (var 0)))) ∈ theory M x := by
  let y := pairT a.degree (pairT (a.retainedRows H v) t)
  let z := pairT a.base (pairT v (pairT t (var 0 : PTm 1)))
  have terms := product_in_model (visibleNat wordWeightBody) (rowSumBody (a.markedCell H))
      a.p (succ H) a.Q y z hp (by
    intro s hs
    have ctx := ipra_uses [a.site_digit_agrees hp ok H v t fit s hs, hs]
    apply of_derivation ctx
    simp only [inst2, subst_visibleNat]
    have h := (word_weight_at a.degree (a.retainedRows H v) t s).eqTrans
      (entry_congr (a.retained_rows_at H v s (item ctx 1)) (.eqRefl _))
    exact q_agree_congr (visible_congr h.eqSymm) (row_sum_at _ _ _ _).eqSymm (item ctx 0)) (by
    intro s _
    apply of_derivation (ipra_uses [hp])
    simp only [inst2, subst_visibleNat]
    exact visible_integral _ _ Prf.hyp0)
  exact of_derivation (ipra_uses [terms])
    (q_agree_congr (visible_product _ _ _).eqSymm (.eqRefl _) Prf.hyp0)

#print axioms word_weight_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

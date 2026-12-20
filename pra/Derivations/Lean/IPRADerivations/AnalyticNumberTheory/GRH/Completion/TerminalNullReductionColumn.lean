import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionGrid

/-! Recover the selected coordinate of the lifted retained product from a column of the signed grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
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
open GaussianRationalSyntheticBounds (natCode)
open RationalGaussianRealPart (embedBody)
open GaussianRationalFubini (column columnBody)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (P b l v : PTm 1) (fit : a.fullFits v ∈ theory M x)
    (hl : lt l a.degree ∈ theory M x)

include hp ok fit hl

theorem grid_column_agrees :
    qAgrees a.p (succ (succ P))
      (visibleNat (entry (liftMul a.p a.degree a.S (succ P) (a.commonFactor (succ P) b)
        (a.retainedProduct (succ P) v)) l))
      (column (a.projectionGrid P b l) v (pw a.degree a.Q) (var 0)) ∈ theory M x := by
  have h := sum_in_model (embedBody (natCode projectedTerm)) (columnBody (a.projectionGrid P b l))
    a.p (succ (succ P)) (pw a.degree a.Q) (a.retainedData P b l v) (pairT v (var 0)) hp
    (fun t _ => a.grid_term_agrees hp ok P b l v fit t)
  have ctx := ipra_uses [hp, hl, h]
  apply of_derivation ctx
  have r := a.projected_retained (succ P) v b l (item ctx 0) (item ctx 1)
  exact q_agree_trans (item ctx 0) (visible_remainder _ _ _ _ (item ctx 0) r.eqSymm)
    (q_agree_congr (visible_sum _ _ _).eqSymm (.eqRefl _) (item ctx 2))

#print axioms grid_column_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

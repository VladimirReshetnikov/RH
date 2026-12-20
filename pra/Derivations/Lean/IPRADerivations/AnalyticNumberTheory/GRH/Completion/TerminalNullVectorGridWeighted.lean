import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridCoordinates

/-! Use only the recovered coefficient digits to pay for the denominator of each weight. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open RationalPrimeDivisibility (sDivisible_mono reverse_agreement)
open VectorJet (project)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def tests (Ω : Set (Fm PTm 1)) (k P b S V r : PTm 1) (A : PTm 2) (s : PTm 1)
    (B : PTm 3) (J c : PTm 1) : Prop :=
  ∀ l : PTm 1, lt l a.degree ∈ Ω →
    comparison Ω a.p k P J (source a P b l A s (traceHeightSum V r r) c)
      (target a P b l S V r B)

theorem weighted (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (H P b l S V r : PTm 1) (hl : lt l a.degree ∈ theory M x)
    (A : PTm 2) (s : PTm 1) (B : PTm 3) (F : PTm 2) (J c : PTm 1)
    (limit : le (depth (succ H + guardDigits a.p F J) J zero) (succ P) ∈ theory M x)
    (cmp : tests a (theory M x) (succ H + guardDigits a.p F J) P b S V r A s B J c) :
    a.weightedAccuracy (theory M x) H P b l S V r (fillingMatrix A s (traceHeightSum V r r))
      (dividedMatrix a.Q b V r (project B l)) F J c := by
  intro j hj
  have e := compare_at a.p (succ H + guardDigits a.p F J) P J _ _ hp limit (cmp l hl) j hj
  have src := projected_source a hp ok P b l hl A s (traceHeightSum V r r) c j
  have ctx := ipra_uses [hp, limit, hl, hj, e, src]
  apply of_derivation ctx
  have primeP := item ctx 0
  have loss := le_trans (depth_lower _ _ _) (item ctx 1)
  have dst := divided_target a P b l S V r B j primeP (item ctx 2)
  refine weight_agreement a.p H (guardDigits a.p F J) _ _ _ primeP
    (guard_covers a.p F J j (item ctx 3)) ?_
  exact agree_chain primeP (sDivisible_mono primeP loss (item ctx 5))
    (agree_chain primeP (item ctx 4) (sDivisible_mono primeP loss (reverse_agreement primeP dst)))

#print axioms weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

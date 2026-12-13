import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridCoordinates

/-! Use only the recovered coefficient digits to pay for the denominator of each weight. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open Primes (prime)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open HeckeColengthResidueSums (scalarVector)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open SpreadCodedPAdicIntegrality (sDivisible_mono)
open VectorJet (sourceColumn slotColumn project reverse_agreement nat_integral)
open RationalArithmetic (multiply)
open RationalFiniteFubini (column)
open SpreadCodedPAdicIntegrality (sDivisible_congr_exp)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def tests (Ω : Set (Fm PTm 1)) (k P b S V r : PTm 1) (A : PTm 2) (s : PTm 1)
    (B : PTm 3) (J c : PTm 1) : Prop :=
  ∀ l : PTm 1, lt l a.degree ∈ Ω →
    comparison Ω a.p k P J (source a P b l A s (traceHeightSum V r r) c)
      (target a P b l S V r B)

theorem weighted (g : Generated M x) (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (H P b l S V r : PTm 1) (hl : lt l a.degree ∈ theory M x)
    (A : PTm 2) (s : PTm 1) (B : PTm 3) (F : PTm 2) (J c : PTm 1)
    (limit : le (depth (succ H + guardDigits a.p F J) J zero) (succ P) ∈ theory M x)
    (cmp : tests a (theory M x) (succ H + guardDigits a.p F J) P b S V r A s B J c) :
    a.weightedAccuracy (theory M x) H P b l S V r (fillingMatrix A s (traceHeightSum V r r))
      (dividedMatrix a.Q b V r (project B l)) F J c := by
  intro j hj
  have e := compare_at a.p (succ H + guardDigits a.p F J) P J _ _ hp limit (cmp l hl) j hj
  have src := projected_source a g hp ok P b l hl A s (traceHeightSum V r r) c j
  have ctx := prepend hp (prepend limit (prepend hl (prepend hj (prepend e (prepend src
    (by simp [Uses] : Uses (theory M x) []))))))
  apply close (maximal M x) ctx
  have primeP := item ctx 0
  have loss := le_trans (depth_lower _ _ _) (item ctx 1)
  have dst := divided_target a P b l S V r B j primeP (item ctx 2)
  refine weight_agreement a.p H (guardDigits a.p F J) _ _ _ primeP
    (guard_covers a.p F J j (item ctx 3)) ?_
  exact agree_chain primeP (sDivisible_mono primeP loss (item ctx 5))
    (agree_chain primeP (item ctx 4) (sDivisible_mono primeP loss (reverse_agreement primeP dst)))

#print axioms weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

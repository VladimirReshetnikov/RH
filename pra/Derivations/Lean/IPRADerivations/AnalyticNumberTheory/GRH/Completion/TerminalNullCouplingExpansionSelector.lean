import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceGrid

/-! Apply the determinant estimate from an expansion of the source jet before the transpose substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open MinorSource (records sites targets width)
open MinorSubst (volume)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open SourceEvaluation (fillings)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open ReplayLinear (gridWidth tariffsAt)
open SiteRead (tableBounds fullNetwork fullLabels)
open GradeBudget (enough histogram)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem expansion_selector (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x)
    (i V G Z w : PTm 1) (L : PTm 2) (columns : tableBounds V a.m a.Q b ∈ theory M x) :
    let A := fullNetwork a V b
    let W := tariffsAt A b
    let E := fullLabels A.m A.Q
    let T := records A.records E V G Z A.m A.Q b
    let S := sites T A.records A.Q
    let Y := targets T A.records A.Q
    let r := width A.records A.Q
    let d := traceHeightSum Y r r
    let U := volume A.Q b A.m
    let R := A.changedRow (fillings T A.records A.Q) r d U L
    let F := jetFunctional d U L
    let H := rowOrder A.p (A.shift D I d w) (clearRow R A.words) i
    let K := LiftSubst.outputWidth A.Q b A.m d (slotTerms b S Y r)
    let J := LiftSubst.sourceGrid A b T d K
    let P := H + VectorGrid.depth (succ H + guardDigits A.p F J) J zero
    lt i A.words ∈ theory M x →
    tupleFits A.Q A.base A.records i ∈ theory M x →
    enough (histogram A V) A.counts A.Q A.N ∈ theory M x →
    le (MinorBudget.total MinorBudget.chargeBody A.records W V A.Q) w ∈ theory M x →
    nonzero (entry R i) ∈ theory M x →
    LiftSubst.sourceExpansion A (theory M x) (succ P) b d J D L →
    clearedEstimate A.p A.J D I C d (slotCost A.p A.Q b d) w A.fees (entry R i) ∈ theory M x := by
  intro A W E T S Y r d U R F H K J P hi fits num charge hq it
  have nil : Uses (theory M x) [] := by simp [Uses]
  have high : le (gridWidth A b T d) J ∈ theory M x :=
    close (maximal M x) nil (le_add_right _ _)
  have wide := close (maximal M x) nil
    (lt_of_lt_of_le (ReplayLinear.grid_room A b T d)
      (show [] ⊢[PRAAx] le (gridWidth A b T d) J from le_add_right _ _))
  have rows := LiftSubst.rows_of_expansion A H b T S Y r D L hp perm it
  exact graded_selector_at a g hp D I C hI hs perm lim b hb i V G Z w L columns J high
    hi fits num charge hq (LiftSubst.graded_of_source A H b S Y r J D I C L hp hI hs hb perm lim wide rows)

#print axioms expansion_selector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

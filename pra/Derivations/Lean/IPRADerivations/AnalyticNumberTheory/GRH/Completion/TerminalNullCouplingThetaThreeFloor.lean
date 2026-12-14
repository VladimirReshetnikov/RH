import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSelectorFloors

/-! # The changed-row estimate at three

The trace height determines the precision. The largest gap for
r positive edges is 2r − 1. No label or edge tests remain. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps positive_gap_at subst_positiveGaps)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open MinorSource (records targets width)
open MinorSubst (volume)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open SourceEvaluation (fillings)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalJetExponential (inertDegree)
open RationalPrimeValuation (nonzero)
open RationalPrimeSumFloor (atLeast)
open TerminalRateAccount (prepend)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num)
open TerminalNullFrame.LiftDual
open ReplayLinear (tariffsAt)
open SiteRead (tableBounds fullNetwork fullLabels)
open GradeBudget (enough histogram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem odd_edges (r J : PTm n) (h : Γ ⊢[PRAAx] le (two*r) (succ J)) :
    Γ ⊢[PRAAx] boundedEdges (positiveGaps two r) J r := by
  unfold boundedEdges
  ipra_enter [hi] with [h] using [subst_positiveGaps]
  ipra_scope i sh Δ shifting [r,J]
  have lim := le_trans (mul_le_mul_left two hi) h
  refine le_congr (positive_gap_at two r' i hi).eqSymm (.eqRefl J') (Order.le_of_lt_succ ?_)
  exact le_congr (by ipra_ring) (.eqRefl _) lim

variable {M : PRAModel} {x : M.V}

theorem three_product_floor (a : FamilyNetwork 1) (g : Generated M x)
    (hJ : le (two*a.r) (succ a.J) ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x)
    (i V G Z w : PTm 1) (L : PTm 2) (c : PTm 1) (k : ZT 1)
    (columns : tableBounds V a.m (threeNetwork a).Q b ∈ theory M x) :
    let z := threeNetwork a
    let p : PTm 1 := num 3
    let D := inertDegree p
    let A := fullNetwork z V b
    let W := tariffsAt A b
    let E := fullLabels A.m A.Q
    let T := records A.records E V G Z A.m A.Q b
    let Y := targets T A.records A.Q
    let r := width A.records A.Q
    let d := traceHeightSum Y r r
    let U := volume A.Q b A.m
    let R := A.changedRow (fillings T A.records A.Q) r d U L
    lt i A.words ∈ theory M x →
    tupleFits A.Q A.base A.records i ∈ theory M x →
    enough (histogram A V) A.counts A.Q A.N ∈ theory M x →
    le (MinorBudget.total MinorBudget.chargeBody A.records W V A.Q) w ∈ theory M x →
    lt d (pw p a.r) ∈ theory M x →
    threeSource a (theory M x) b d L →
    (nonzero c ∈ theory M x → nonzero (entry R i) ∈ theory M x →
      selectorTariff p A.J D D (p+one) d (slotCost p A.Q b d) w A.fees
        (k - RationalPrimeValuation.value p c) ∈ theory M x) →
    atLeast p k (RationalArithmetic.multiply c (entry R i)) ∈ theory M x := by
  intro z p D A W E T Y r d U R hi fits count charge cut src tariff
  let Δ := [le (two*a.r) (succ a.J)]
  have ctx : Uses (theory M x) Δ := prepend hJ (by simp [Uses])
  have hp : Δ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have h5 : Δ ⊢[PRAAx] neg (dvd p (num 5)) :=
    .impI (not_dvd_num 5 3 (by decide) (by decide) (.eqRefl _) .hyp0)
  have routes := cyclotomic_routes { a with p := p, edges := positiveGaps two a.r }
    (num 5) (num 5) (num 5) hp (.eqRefl _) h5
  exact comparison_product_floor z g (close (maximal M x) ctx hp) D D (p+one)
    (close (maximal M x) ctx (le_refl D))
    (close (maximal M x) ctx (TerminalJetExponential.inert p hp))
    (close (maximal M x) ctx routes.andE₁)
    (close (maximal M x) ctx (odd_edges a.r a.J Prf.hyp0))
    b hb i V G Z w L c k columns hi fits count charge
    (comparison_of_three_source a g b d L cut src) tariff

#print axioms odd_edges
#print axioms three_product_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

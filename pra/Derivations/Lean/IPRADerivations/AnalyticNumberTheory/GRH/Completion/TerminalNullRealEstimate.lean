import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealSigned

/-! The local estimate with the exact signed Schur sum and the
full Gaussian determinant jet at one replay. The remaining expansion
hypothesis concerns only supported indices of the specified degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalGaussianEmbedding (scalarZero)
open GaussianRationalHorner (qzero)
open TerminalJetDivisibility (coefficient)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalModelNumerals (Generated)
open Primes (prime)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (rowDenominator)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (R i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x) (hq : nonzero (entry R i) ∈ theory M x)

include g hp hI hs perm lim hb ok hi fits hq

theorem signed_gaussian_estimate (S V r w : PTm 1)
    (layout : slotLayout a.Q b S V r ∈ theory M x)
    (cmp :
      let d := traceHeightSum V r r
      let u := a.shift D I d w
      let H := rowOrder a.p u (clearRow R a.words) i
      ∀ l : PTm 1, lt l a.degree ∈ theory M x →
        let t := a.signedSchur (succ H) b R l
        dvd (pw a.p (succ H)) (pw a.p u * zabs t) ∉ theory M x →
        a.gaussianComparison D I (theory M x) b S V r H (pw a.p u) (rowDenominator R a.words) t) :
    let d := traceHeightSum V r r
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q b d) w a.fees (entry R i) ∈ theory M x := by
  refine a.signed_column_estimate g hp D I C hI hs perm lim b hb ok R i hi fits hq S V r w layout ?_
  intro d u H l hl t live
  exact a.signed_gaussian_terms D I b S V r H (pw a.p u) (rowDenominator R a.words) t
    layout (cmp l hl live)

#print axioms signed_gaussian_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

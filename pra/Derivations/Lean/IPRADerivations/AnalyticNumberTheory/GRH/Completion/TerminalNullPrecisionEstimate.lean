import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionWitness

/-! Select product lifts at any additional precision. The valuation
estimate does not pay for the extra digits used to replay the terms. -/

set_option autoImplicit false
set_option maxHeartbeats 2550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf rowDenominator)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalModelNumerals (Generated)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetExponential (scales)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem lifted_precision_estimate
    (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (R i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x) (hq : nonzero (entry R i) ∈ theory M x)
    (v S V r w : PTm 1)
    (layout : slotLayout a.Q b S V r ∈ theory M x)
    (cmp :
      let d := traceHeightSum V r r
      let u := a.shift D I d w
      let H := rowOrder a.p u (clearRow R a.words) i
      let K := H + v
      ∀ l : PTm 1, lt l a.degree ∈ theory M x →
        ∃ (f : ZB) (y : PTm 1), a.readsProducts (theory M x) K b l f y ∧
          (let t := a.liftedSchur R f y
           dvd (pw a.p (succ H)) (pw a.p u * zabs t) ∉ theory M x →
             a.precisionComparison D I (theory M x) b S V r H K (pw a.p u) (rowDenominator R a.words) t)) :
    let d := traceHeightSum V r r
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q b d) w a.fees (entry R i) ∈ theory M x := by
  intro d
  let T := clearRow R a.words
  let u := a.shift D I d w
  let H := rowOrder a.p u T i
  obtain ⟨l,hl,choose⟩ := a.precision_witness g hp b hb ok R i hi fits hq u v
  obtain ⟨f,y,read,compare⟩ := cmp l hl
  have live := choose f y read
  have use := prepend hp (prepend hi (prepend hq (by simp [Uses] : Uses (theory M x) [])))
  have den := close (maximal M x) use (clear_denominator R a.words i (item use 1))
  have nz := close (maximal M x) use
    (clear_value a.p R a.words i (item use 0) (item use 1) (item use 2)).andE₁
  have result := a.precision_jet g hp D I C hI hs perm lim T i b S V r w (H+v)
    (rowDenominator R a.words) (a.liftedSchur R f y) nz den layout live (compare live)
  have ctx := prepend result use
  exact close (maximal M x) ctx (estimate_of_clear _ _ _ _ _ _ _ _ _ _ _ _
    (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 0))

#print axioms lifted_precision_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

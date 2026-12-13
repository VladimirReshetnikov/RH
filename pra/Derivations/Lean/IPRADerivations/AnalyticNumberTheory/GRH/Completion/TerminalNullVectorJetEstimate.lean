import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetPrices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWideJetFull

/-! A single vector matrix suffices for all detectors. Both remaining
comparisons are equations of vectors of natural residues, one per source
column and one per supported row. The hypotheses are sufficient only. -/

set_option autoImplicit false
set_option maxHeartbeats 1680000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode natCode_multiply)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalIntegerNormalization (normalize integerCode)
open RationalDeterminantPrimeIntegral (integral)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalJetDivisibility (coefficient subst_coefficient)
open HeckeColengthResidueSums (coordinateBody coordinate_body_at weightedCoordinate weightedVector
  weighted_vector_at subst_weightedCoordinate subst_weightedVector)
open GaussianRationalFubini (columnBody column_entry rowBody row_entry)
open RationalFiniteFubini (column row)
open TerminalJetChain (first first_at second second_at)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalPrimeValuation (nonzero)
open Valuation (val)
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalFillingKronecker (totalDegree)
local notation "ν" => RationalPrimeValuation.value
open FamilyNetwork (fullWidth)
open TerminalJetExponential (scales)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x)

include g hp hI hs perm lim hb ok hi fits

theorem derivative_estimate (S V r w : PTm 1) (A : PTm 2) (s U : PTm 1) (G : PTm 2)
    (hq : nonzero (entry (a.changedRow A s (traceHeightSum V r r) U G) i) ∈ theory M x)
    (layout : slotLayout a.Q b S V r ∈ theory M x)
    (cmp :
      let d := traceHeightSum V r r
      let R := a.changedRow A s d U G
      let J := fullWidth d U (commonWidth A s d a.fullWords)
      let F := jetFunctional d U G
      let u := a.shift D I d w
      let H := rowOrder a.p u (clearRow R a.words) i
      let P := H + guardDigits a.p F J
      ∃ B : PTm 3, columns a (theory M x) P b S V r A s B J (pw a.p u) ∧
        rows a (theory M x) b S V r F B J) :
    let d := traceHeightSum V r r
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q b d) w a.fees
      (entry (a.changedRow A s d U G) i) ∈ theory M x := by
  obtain ⟨B,cols,prices⟩ := cmp
  refine a.full_derivative_estimate g hp D I C hI hs perm lim b hb ok i hi fits S V r w A s U G
    hq layout ?_
  intro d R J F u H P l hl _ _
  exact ⟨project B l,column_accuracy a g P b l S V r A s B J (pw a.p u) hp hl cols,
    row_prices a b l S V r F B J hp hl prices⟩

#print axioms derivative_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet

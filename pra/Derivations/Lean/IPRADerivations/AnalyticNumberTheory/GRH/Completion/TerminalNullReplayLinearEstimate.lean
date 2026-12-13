import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearTest

/-! A lifted linear map suffices. Use its actual coefficient matrix for both the point comparison and the derivative rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1370000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector weighted_vector_at weightedCoordinate coordinateBody
  coordinate_body_at scalarVector scalar_vector_at)
open VectorJet (residue subst_residue fixedColumn fixed_column_at weights weights_at combine)
open Primes (prime)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSubst (volume)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)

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
    (J : PTm 1)
    (wide : le (commonWidth A s (traceHeightSum V r r) a.fullWords) J ∈ theory M x)
    (room : lt (pw (succ (traceHeightSum V r r)) U * traceHeightSum V r r * slotCount a.Q b)
      J ∈ theory M x)
    (cmp :
      let d := traceHeightSum V r r
      let R := a.changedRow A s d U G
      let F := jetFunctional d U G
      let u := a.shift D I d w
      let H := rowOrder a.p u (clearRow R a.words) i
      let k := succ H + guardDigits a.p F J
      let P := H + VectorGrid.depth k J zero
      ∃ R' : PTm 1, comparison a (theory M x) k P b S V r A s R' U J (pw a.p u) ∧
        LiftSubst.rowTest a (theory M x) H R' U b S V r J F) :
    let d := traceHeightSum V r r
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q b d) w a.fees
      (entry (a.changedRow A s d U G) i) ∈ theory M x := by
  obtain ⟨Y,eq,test⟩ := cmp
  refine VectorGrid.derivative_estimate a g hp D I C hI hs perm lim b hb ok i hi fits
    S V r w A s U G hq layout J wide ?_
  intro d R F u H k P
  refine ⟨substitution a P b d Y U,?_,LiftSubst.rows_of_test a H Y U b S V r J F hp test room⟩
  refine vector_tests a g hp k P b S V r A s Y U J (pw a.p u) room ?_ eq
  exact close (maximal M x) (by simp [Uses] : Uses (theory M x) [])
    (le_trans (VectorGrid.depth_lower k J zero) (le_trans (le_add_left _ _) (le_succ_self P)))

#print axioms derivative_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

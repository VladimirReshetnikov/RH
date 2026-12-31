import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftRange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryResponseLists
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPacketSources

/-! # Sources of the marked response lists

At a complete cutoff, every copied response comes from an actual
class on the final lift list. The common coefficient column needs
only the pure generator trace estimate and the group order bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 86000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Simultaneous)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.Table (cell label_row_at)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (rankCount)
open PrincipalSlots (first second width places groupRow groupSize liftBody markedWeight markedParameter)
open TerminalCoefficientColumn (column columnSources kernel_sources)
open TerminalGeneratorHankel (close)

variable {M : PRAModel} {z : M.V} {b x h j k t A m D E H : PTm 1}

theorem dominatesAt.marked_sources (hx : dominatesAt M z x)
    (hd : lt two D ∈ theory M z) (cost : le (groupSize x*D) E ∈ theory M z)
    (cap : le (groupSize x) H ∈ theory M z) (g : close A m E ∈ theory M z) :
    let N := groupSize x
    columnSources A m D H (column markedWeight m N (inst1 markedParameter x)) N ∈ theory M z := by
  ipra_derive [bd := hx.principal_parameters.1,pr := hx.marked_kernel,hd,cost,cap,g]
  exact kernel_sources (d := inst1 width x) (f := inst1 places x)
    (q := inst1 first x) (p := inst1 second x) bd.andE₁.andE₁ bd.andE₂.andE₁.andE₁
    pr.andE₁ pr.andE₂ hd cost cap g

theorem dominatesAt.response_origin (hx : dominatesAt M z x)
    (complete : Simultaneous M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x)
    (L V : PTm 1) (hh : lt h (rowCount b x) ∈ theory M z)
    (hj : lt j k ∈ theory M z) (hs : lt (entry L j) (groupSize x) ∈ theory M z)
    (ht : lt t (groupSize x) ∈ theory M z) :
    ∃ v, lt v (liftCount b x) ∈ theory M z ∧
      (entry (cell (responseLists b x b L V k) h j) t ≐ entry (entry V j) v) ∈ theory M z := by
  let F := liftBody b x h b (groupRow x (entry L j))
  refine ⟨inst2 F t (var 0),(hx.lift_body_lookup complete hh ht (hx.group_point hs)).1,?_⟩
  ipra_derive [e := response_list_at b L V hh hj,ht]
  exact (entry_congr e (.eqRefl t)).eqTrans (label_row_at F (var 0) (entry V j) ht)

#print axioms dominatesAt.marked_sources
#print axioms dominatesAt.response_origin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

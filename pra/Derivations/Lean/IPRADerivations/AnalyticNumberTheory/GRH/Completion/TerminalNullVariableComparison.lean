import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableReadout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionOrdinary

/-! Construct one ordinary matrix from the two polynomial tests in the generated model. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingTraceLabelCounts (degreeCounts traceHeightSum)
open TerminalFillingKronecker (totalDegree)
open TerminalJetDivisibility (coefficient)
open MinorSubst (directionRow slotImage volume)
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open RationalArithmetic (multiply)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem comparison (P b l S V r : PTm 1) (A : PTm 2) (s J c D I : PTm 1) (F : PTm 2)
    (Y G C m : PTm 1)
    (accuracy :
      let d := traceHeightSum V r r
      let L := d * pw (succ d) (volume a.Q b m)
      ∀ j : PTm 1, lt j J ∈ theory M x →
        agreesAt a.p (succ P)
          (multiply (natCode c) (a.retainedCoefficient P b l A s d j))
          (fstT (exponentCoefficient (slotImage Y G C m a.Q b S V r) L j)) ∈ theory M x)
    (action :
      let d := traceHeightSum V r r
      let U := slotCount a.Q b
      let L := d * pw (succ d) (volume a.Q b m)
      ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ theory M x →
        (coefficient (slotFilling b S V r) r d i ≐ qzero) ∉ theory M x →
        (totalDegree (degreeCounts (succ d) i U) U ≐ d) ∈ theory M x →
        ∃ t : PTm 1, a.poweredCoefficient D I (theory M x) P t ∧
          (RationalFiniteSum.sum (rowTerms (directionRow Y G C m a.Q b (succ d) i) L F)
            J (var 0) ≐ multiply (natCode (inst2 (slotFactor a.Q b V r) i (var 0))) t) ∈ theory M x) :
    ∃ Z : PTm 3, a.ordinaryAccuracy (theory M x) P b l S V r A s Z J c ∧
      a.ordinaryAction D I (theory M x) b S V r P F Z J := by
  let d := traceHeightSum V r r
  refine ⟨matrix Y G C m a.Q b d, ?_, ?_⟩
  · intro j hj
    have ctx := prepend (accuracy j hj) (by simp [Uses] : Uses (theory M x) [])
    exact close (maximal M x) ctx (agree_congr (.eqRefl _)
      (matrix_column Y G C m a.Q b S V r j).eqSymm (item ctx 0))
  · intro i hi live degree
    obtain ⟨t,ht,h⟩ := action i hi live degree
    refine ⟨t,ht,?_⟩
    have ctx := prepend degree (prepend h (by simp [Uses] : Uses (theory M x) []))
    apply close (maximal M x) ctx
    have read := matrix_row Y G C m a.Q b d i F J (var 0 : PTm 1)
      (by
        simp only [slot_inst]
        exact item ctx 0)
    simp only [slot_inst] at read
    exact read.eqTrans (item ctx 1)

#print axioms comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

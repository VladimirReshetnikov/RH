import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetSum

/-! For a source jet, the supported row premise of the comparison reduces
to the powered-coefficient test on the explicit divided-power pullback. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingTraceLabelCounts (degreeCounts traceHeightSum)
open TerminalFillingKronecker (totalDegree)
open TerminalJetDivisibility (coefficient exponents_at factorial_terms_at)
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open RationalArithmetic (multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem source_comparison (P b l S V r : PTm 1) (A : PTm 2) (s J c D I : PTm 1) (F : PTm 2)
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
      ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ theory M x →
        (coefficient (slotFilling b S V r) r d i ≐ qzero) ∉ theory M x →
        (totalDegree (degreeCounts (succ d) i U) U ≐ d) ∈ theory M x →
        a.poweredCoefficient D I (theory M x) P (sourcePullback Y G C m a.Q b d i F J)) :
    let d := traceHeightSum V r r
    ∃ Z : PTm 3, a.ordinaryAccuracy (theory M x) P b l S V r A s Z J c ∧
      a.ordinaryAction D I (theory M x) b S V r P (jetFunctional d (volume a.Q b m) F) Z J := by
  intro d
  refine MonomialValue.comparison a P b l S V r A s J c D I _ Y G C m accuracy ?_
  intro _d _U _L i hi live degree
  refine ⟨_, action i hi live degree, ?_⟩
  have ctx := prepend degree (by simp [Uses] : Uses (theory M x) [])
  apply close (maximal M x) ctx
  unfold slotFactor
  rw [factorial_terms_at,exponents_at]
  simp only [slot_inst]
  exact direction_row_jet Y G C m a.Q b d i F J (item ctx 0)

#print axioms source_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

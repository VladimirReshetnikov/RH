import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetTransform
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesNetwork

/-! Transport the actual network replay to the pulled-back source row.
The only polynomial comparisons are at the selected exponential orders. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (series residue subst_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem network_pullback (g : Generated M x)
    (Y G C m N d i D I W A B r H J V E X c F R Z t k P : PTm 1)
    (matchH :
      let T := orderPullback (directionWeights Y G C m a.Q N d i) W A B J
      let U := xiTable a.p E (a.networkGamma E X c F t) R Z t
      ∀ h : PTm 1, lt h H ∈ theory M x → (residue a.p D I h ≐ r) ∈ theory M x →
        (inst2 T h (var 0) ≐ orderCoefficient V U E k h) ∈ theory M x)
    (ht : a.poweredCoefficient D I (theory M x) P (a.networkSeries D I V E X c F R Z t k r H)) :
    a.poweredCoefficient D I (theory M x) P
      (sourcePullback Y G C m a.Q N d i (seriesCoefficients a.p D I W A B r H) J) := by
  let T := orderPullback (directionWeights Y G C m a.Q N d i) W A B J
  let U := xiTable a.p E (a.networkGamma E X c F t) R Z t
  have h := orders_match g T a.p D I V U E k r H matchH
  obtain ⟨L,s,rows,read⟩ := ht
  refine ⟨L,s,rows,?_⟩
  have ctx := prepend h (prepend read (by simp [Uses] : Uses (theory M x) []))
  apply close (maximal M x) ctx
  exact (source_series Y G C m a.Q N d i a.p D I W A B r H J V U E k (item ctx 0)).eqTrans
    (item ctx 1)

#print axioms network_pullback

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentEstimate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleData

/-! Test the actual network input tables and the transposed order polynomials at each grid point. -/

set_option autoImplicit false
set_option maxHeartbeats 2850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSubst (digitTotal transposedOrders transpose_series_eq seriesCoefficients)
open MinorSource (table)
open TerminalFillingKronecker (labelRange)
open Primes (prime)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def sampledOrders (T G C m b d i D I W A B r H J P u : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  ∃ (V : PTm 2) (E : PTm 1) (X : PTm 2) (c F R : PTm 1) (Z : PTm 2) (t L K : PTm 1),
    le i E ∈ Ω ∧ labelRange F t a.r ∈ Ω ∧
    (∀ y : PTm 1, lt y (size a) ∈ Ω →
      let Y := table T a.records (inst2 (nodes a) y (var 0)) a.Q
      let v := inst2 V y (var 0)
      let z := inst2 Z y (var 0)
      let x := inst2 X y (var 0)
      transposedOrders a Y G C m b d i D I W A B r H J v E x c F R z t Ω ∧
      a.networkSampleData Ω D I P v E x c F R z t i L K) ∧
    polynomialSamples a T u (a.networkSampleProgram D I P V E X c F R Z t i r H L K)
      (seriesCount a.p E R t (succ (H*E+i)) H) Ω

theorem sampled_readout (g : Generated M x) (T G C m b d i D I W A B r H J P u : PTm 1)
    (hp : prime a.p ∈ theory M x) (perm : a.permutation ∈ theory M x)
    (hi : lt i (pw (succ d) (slotCount a.Q b)) ∈ theory M x)
    (degree : (digitTotal (succ d) (slotCount a.Q b) i ≐ d) ∈ theory M x)
    (data : sampledOrders a T G C m b d i D I W A B r H J P u (theory M x)) :
    networkReadout a T D I P u (jets T a.records G C m a.Q b d i (nodes a)
      (seriesCoefficients a.p D I W A B r H) J) (theory M x) := by
  obtain ⟨V,E,X,c,F,R,Z,t,L,K,bound,hf,row,pay⟩ := data
  let Q := a.pairingGrid P F L t E
  refine ⟨V,E,a.sampleGammas E X c F t,chosenExponents a.edges F t,R,Z,t,i,r,H,
    a.gradeGrid D I F L t E,Q,K,a.sampleQuotients E X c F t Q K,?_,pay⟩
  intro y hy
  obtain ⟨compare,raw⟩ := row y hy
  rw [sample_series_at, a.sample_gammas_at, a.sample_quotients_at]
  refine ⟨?_,a.network_sample_data D I P _ E _ c F R _ t i L K hp perm hf raw⟩
  have eq := transpose_series_eq a g _ G C m b d i D I W A B r H J _ E _ c F R _ t
    degree hi bound compare
  have ctx := prepend eq (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx
    ((jets_at T a.records G C m a.Q b d i (nodes a) _ J y).eqTrans (item ctx 0))

#print axioms sampled_readout

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

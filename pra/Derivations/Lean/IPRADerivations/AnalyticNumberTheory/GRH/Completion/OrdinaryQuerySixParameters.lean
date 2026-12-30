import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPaidTotal

/-! # Arithmetic feasibility of the ordinary determinant criterion

The full multiplier criterion and the six-parameter test are equivalent
at fixed degree and column count. The implication to iPRA provability
of ordinary RH still requires witnesses in every dominant generated model. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open RHEndpointUnit (cutoff)
open RationalGaussianEmbedding (scalarOne)

theorem six_iff_multiplier {M : PRAModel} {x : M.V} (gen : Generated M x)
    (q : Request) (m P r U e k : PTm 1) :
    sixTests q m P r U e k (theory M x) ↔
      ∃ (τ d : PTm 1) (a : TerminalCorrectedGram.Data 1) (G V : ZB) (g v : PTm 1),
        a.degree = e ∧ a.columnCount = k ∧
        multiplierTests q m P τ d r U a G V g v (theory M x) := by
  rw [six_iff_joint gen]
  constructor
  · rintro ⟨τ,d,G,paid⟩
    obtain ⟨V,test⟩ := (exact_volume_tests_iff gen q m P τ d r U (dimensions e k)
      G scalarOne scalarOne).mp (exact_of_joint gen q m P τ d r U e k G paid)
    exact ⟨τ,d,dimensions e k,G,V,scalarOne,scalarOne,rfl,rfl,test⟩
  · rintro ⟨τ,d,a,G,V,g,v,rfl,rfl,test⟩
    have paid := (exact_volume_tests_iff gen q m P τ d r U a G g v).mpr ⟨V,test⟩
    exact ⟨τ,d,_,joint_of_exact gen q m P τ d r U a G g v paid⟩

theorem rh_of_six_at_cutoff
    (h : let q := (ordinary cutoff).actual cutoff cutoff
         ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
           ∃ m P r U e k, sixTests q m P r U e k (theory M x)) :
    RHDerivable := by
  apply rh_of_multipliers_at_cutoff
  intro M x gen dom
  obtain ⟨m,P,r,U,e,k,test⟩ := h M x gen dom
  let q := (ordinary cutoff).actual cutoff cutoff
  obtain ⟨τ,d,a,G,V,g,v,_,_,paid⟩ := (six_iff_multiplier gen q m P r U e k).mp test
  exact ⟨m,P,τ,d,r,U,a,G,V,g,v,paid⟩

#print axioms six_iff_multiplier
#print axioms rh_of_six_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleOrdered
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentSpot

/-! One table of mixed directions with its residual charge supplies all lower indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open Primes (prime)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def mixedInputs (Ω : Set (Fm PTm 1)) (D I P W N X c F J B m k T : PTm 1) : Prop :=
  integralVariables a.p N X (a.Q*c) ∈ Ω ∧ noConstants X (a.Q*c) ∈ Ω ∧
  TerminalJetExponential.coefficients a.p B m ∈ Ω ∧
  TerminalJetExponential.coefficients a.p W (succ N) ∈ Ω ∧
  ∀ b z : PTm 1, seriesSpot a.p N (a.networkGamma N X c F m)
      (chosenExponents a.edges F m) J m k b z ∈ Ω →
    indicesAdmissible a.Q a.N a.degree (tableItem T b z) ∈ Ω ∧
    a.oneDirection P D I F b (tableItem T b z) ∈ Ω

theorem mixed_inputs_mono (D I P W N X c F J B m i k T : PTm 1)
    (hp : prime a.p ∈ theory M x) (h : le i k ∈ theory M x)
    (data : a.mixedInputs (theory M x) D I P W N X c F J B m k T) :
    a.mixedInputs (theory M x) D I P W N X c F J B m i T := by
  obtain ⟨hx,h0,hb,hw,dirs⟩ := data
  refine ⟨hx,h0,hb,hw,?_⟩
  intro b z spot
  have ctx := prepend hp (prepend h (prepend spot (by simp [Uses] : Uses (theory M x) [])))
  exact dirs b z (close (maximal M x) ctx (Blend.spot_mono _ _ _ _ _ _ _ _ _ _
    (item ctx 0) (item ctx 1) (item ctx 2)))

theorem mixed_inputs_residual (D I P W N X c F J B m k T : PTm 1)
    (data : a.mixedInputs (theory M x) D I P W N X c F J B m k T) :
    a.networkSampleData (theory M x) D I P W N X c F J B m k T
      (residualGrid a.p (a.pairingGrid P F T m N) N m) := by
  obtain ⟨hx,h0,hb,hw,dirs⟩ := data
  refine ⟨hx,h0,hb,hw,?_⟩
  intro b z spot
  obtain ⟨ad,budget⟩ := dirs b z spot
  exact ⟨ad,a.residual_at P D I F T m N b z spot.1 spot.2.1 budget⟩

#print axioms mixed_inputs_mono
#print axioms mixed_inputs_residual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

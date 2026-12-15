import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeRead

/-! # What must agree with the global source at three

The arithmetic data are fixed before selecting a word. For each
word compare a single normalized vector with the scalar target.
The exponent now uses only the cyclic calculation in the base
packet. The degree-zero case still requires integrality. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalModelNumerals (Generated)
open TerminalJetExponential (inertDegree)
open LeanProofs.IPRA.PTm (num)

variable {M : PRAModel} {x : M.V}

def threeSource (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1)) (b d : PTm 1) (G : PTm 2) : Prop :=
  weightedSource (threeNetwork a) Ω b d two (threeExponent a b d) G

theorem comparison_of_three_source (a : FamilyNetwork 1) (gen : Generated M x)
    (b d : PTm 1) (G : PTm 2)
    (cut : lt d (pw (num 3) a.r) ∈ theory M x)
    (src : threeSource a (theory M x) b d G) :
    comparison (threeNetwork a) (theory M x) b (inertDegree (num 3)) d G := by
  refine comparison_of_weighted_source (threeNetwork a) gen b d two (threeExponent a b d) G src ?_
  intro hd S p q D u R L V
  obtain ⟨hp,perm,hs,proj⟩ := three_conditions a b d S zero zero hd cut
  let data := threeResult a b d S zero zero
  refine ⟨hp, perm, hs, data.1, ?_⟩
  have ctx := prepend hd (prepend proj (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx (network_projection_congr (threeNetwork a) b D D d R S (L u) V
    data.1 data.2 _ (three_exponent a b d S zero zero (item ctx 0)) (item ctx 1))

#print axioms comparison_of_three_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

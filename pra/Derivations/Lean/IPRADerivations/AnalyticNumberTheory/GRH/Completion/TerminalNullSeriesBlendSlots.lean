import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendRecord

/-! Carry the selected occurrences from one power record to another.
No integrality premise is imposed on the input scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation maximal)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def replaySlots (D I : PTm 1) (Ω : Set (Fm PTm 1)) (P v : PTm 1) : Prop :=
  ∀ j : PTm 1, lt j (powerLength v) ∈ Ω →
    outerFactorRealized Ω a.p a.degree a.S (succ P) a.m a.J a.N a.directions a.marks a.counts
      a.forward a.inverse a.edges a.r a.Q D I
      (picked a.p (powerIndices v) (powerGrades v) j)
      (picked a.p (powerIndices v) (powerValues v) j)

theorem replay_reweight (D I P u v c : PTm 1) (h : (u ≐ reweight v c) ∈ theory M x)
    (rows : a.replaySlots D I (theory M x) P v) :
    a.replaySlots D I (theory M x) P u := by
  intro j hj
  have use := ipra_uses [h, hj]
  have e := reweight_slots u v c (item use 0)
  have hj' := of_derivation use (lt_congr (.eqRefl _) e.andE₁ Prf.hyp1)
  obtain ⟨l,b,z,C,k,t,y,hl,hb,hz,deg,hk,hy,grade,coord⟩ := rows j hj'
  have same := of_derivation use (same_picks a.p u v j e)
  exact ⟨l,b,z,C,k,t,y,hl,hb,hz,deg,hk,hy,
    of_derivation (ipra_uses [same, grade]) (Prf.hyp0.andE₁.eqTrans Prf.hyp1),
    of_derivation (ipra_uses [same, coord]) (Prf.hyp0.andE₂.eqTrans Prf.hyp1)⟩

theorem replay_empty (D I P u : PTm 1) (h : (u ≐ emptyPack) ∈ theory M x) :
    a.replaySlots D I (theory M x) P u := by
  intro j hj
  have use := ipra_uses [h, hj]
  apply False.elim
  refine (maximal M x).1 use (lt_zero_absurd _ (lt_congr (.eqRefl _) ?_ Prf.hyp1))
  have hu : _ ⊢[PRAAx] u ≐ emptyPack := item use 0
  ipra_rw [hu] using [subst_powerLength]
  exact pack_length _ _ _ _ _ _

#print axioms replay_reweight
#print axioms replay_empty

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

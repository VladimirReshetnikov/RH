import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitBessel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionAmbient

/-! Compile a sample from an arbitrary packet seed by moving just its class addresses. The projector rank supplies positivity of the class block width. The ambient action is a theorem of the class arithmetic. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open GaussianRationalRowElimination (shape)
open GaussianRationalRankNullityCriterion (rank_bound)
open SpreadColumnBasis (rank_of_coisometry)
open SpreadInducedAction (coisometry)
open SpreadGreedyStack (fields target)
open SpreadPacketAction (block byClass laws operator)
open SpreadTranslatedUnitary (action)
open TerminalContext (Consistent Uses close)

variable {Γ : List (Fm PTm 1)} {Ω : Set (Fm PTm 1)}
variable {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

def compile (r : PTm 2) : OrbitSample s t := { p with P := byClass p.P r }

theorem block_read : Γ ⊢[PRAAx] block frontReader p.inner ≐ p.K := by
  have e := front_at (Γ := Γ) p.j₀ p.d p.R p.m p.key p.payload
  refine e.sndE.fstE.eqTrans ?_
  ipra_eval [key,sampleKey]

theorem block_positive
    (hv : Γ ⊢[PRAAx] le one p.a.columns) (sq : Γ ⊢[PRAAx] shape p.Q p.a.columns p.R)
    (iso : Γ ⊢[PRAAx] coisometry p.Q p.a.columns p.R) :
    Γ ⊢[PRAAx] le one p.K := by
  have hm := le_trans hv (le_congr (rank_of_coisometry p.Q p.a.columns p.R sq iso)
    (.eqRefl _) (rank_bound _ _ _))
  exact OrderTactics.one_le_of_mul_left hm

theorem class_action (r π ι : PTm 2)
    (hv : Γ ⊢[PRAAx] le one p.a.columns) (sq : Γ ⊢[PRAAx] shape p.Q p.a.columns p.R)
    (iso : Γ ⊢[PRAAx] coisometry p.Q p.a.columns p.R)
    (e : Γ ⊢[PRAAx] laws r π ι (succ p.j₀) p.a.classes p.inner) :
    Γ ⊢[PRAAx] action (p.compile r).ambientPacket π ι (operator r frontReader)
      (succ p.j₀) p.R p.d p.inner :=
  SpreadPacketAction.ambient p.P r π ι frontReader _ p.K p.a.classes p.d _ p.block_read
    (fields p.j₀ p.d p.R p.m (pairT p.key p.payload)).andE₂.andE₂.andE₁ (p.block_positive hv sq iso) e

theorem class_action_mem (r π ι : PTm 2) (max : Maximal Consistent Ω)
    (hv : le one p.a.columns ∈ Ω) (sq : shape p.Q p.a.columns p.R ∈ Ω)
    (iso : coisometry p.Q p.a.columns p.R ∈ Ω)
    (e : laws r π ι (succ p.j₀) p.a.classes p.inner ∈ Ω) :
    action (p.compile r).ambientPacket π ι (operator r frontReader) (succ p.j₀) p.R p.d p.inner ∈ Ω := by
  let Δ := [le one p.a.columns,shape p.Q p.a.columns p.R,coisometry p.Q p.a.columns p.R,
    laws r π ι (succ p.j₀) p.a.classes p.inner]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  exact close max (Γ := Δ) (by simp [Δ,Uses,hv,sq,iso,e])
    (p.class_action r π ι (get 0) (get 1) (get 2) (get 3))

#print axioms block_read
#print axioms block_positive
#print axioms class_action
#print axioms class_action_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

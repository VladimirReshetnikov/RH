import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitPilot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiteralPlans

/-! Specialize the ordinary requirements to the occupied empty diagram
and the singleton level. The model supplies a volume witness. The rank
computation makes the complementary gamma multiplicity zero. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item quoted Exponents entries determinants budget)
open TerminalLatticeSample (OrbitSample fieldInput liveEntries identifies polynomial witness)
open TerminalModelNumerals (Generated)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadPacketAction (Levels)
open RHEndpointUnit (cutoff)
open UnitPacket (level sourcePlan packet pilot sample)

def unitPlans (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  let s := r.movingInputs
  let t := movingOrder r.tailOrder
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    let Ω := theory M x
    ∃ (p : OrbitSample s t) (A C F : PTm 1) (c : ZT 1) (g v : Exponents),
      let X := pilot s t
      let b := staged (packet p) level (sourcePlan p).K A C X c g v
      let q := sample p A C X c g v
      identifies b C Ω ∧ entries q g v ∈ Ω ∧
      (determinants q (quoted b c g v) ∈ Ω ∨ zle (budget q).covolume c ∈ Ω) ∧
      le one p.M ∈ Ω ∧ le one F ∈ Ω ∧ fieldInput q.data q.L q.r ∈ Ω ∧
      (∃ j, witness (polynomial q.L q.data.volume) q.data.degree j ∈ Ω) ∧
      remaining q F Ω ∧ costs q F c g v ∈ Ω

theorem UnitPacket.live {M : PRAModel} {x : M.V}
    {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1}
    (q : OrbitSample s t) (j : PTm 1)
    (cols : (q.a.columns ≐ one) ∈ theory M x) (hr : (q.r ≐ one) ∈ theory M x)
    (vol : witness (polynomial q.L q.data.volume) q.data.degree j ∈ theory M x) :
    liveEntries q.data q.L q.r zero j ∈ theory M x := by
  have use := prepend cols <| prepend hr <| prepend vol (by simp [Uses] : Uses (theory M x) [])
  have eq := le_congr (item use 0).eqSymm (item use 1).eqSymm (le_refl one)
  exact close (maximal M x) use (.andI (.orI₁ eq) (item use 2))

theorem literal_of_unit (y : PTm 1) (h : unitPlans y) : literalPlans y := by
  intro M x gen dom
  obtain ⟨p,A,C,F,c,g,v,conj,scalar,det,hM,hF,field,⟨j,vol⟩,primes,pay⟩ := h M x gen dom
  let r := (ordinary y).actual cutoff y
  let X := pilot r.movingInputs (movingOrder r.tailOrder)
  let q := sample p A C X c g v
  have max := maximal M x
  have empty : Uses (theory M x) [] := by simp [Uses]
  have degree : le one p.a.degree ∈ theory M x :=
    close max (prepend field empty) Prf.hyp0.andE₁
  have valid := close max empty (Levels.trivial_valid one (le_refl one))
  have hk := close max empty (le_congr (.eqRefl _) (UnitPacket.width p).eqSymm (le_refl one))
  have onePos := close max empty (le_refl one)
  have filled := close max empty (UnitPacket.occupied p A C X c g v)
  have cols := close max empty (UnitPacket.columns p A C X c g v)
  have hr := UnitPacket.rank dom y p A C X c g v hM degree
  have good := UnitPacket.live q j cols hr vol
  have tracked := UnitPacket.tracks dom y p A C c g v hM degree
  exact ⟨sourcePlan p,level,A,C,X,zero,F,c,g,v,conj,tracked,scalar,det,valid,hk,hM,
    filled.1,filled.2,onePos,hF,onePos,field,⟨zero,j,good⟩,degree,primes,pay⟩

theorem rh_of_unit_plans (first : unitPlans cutoff)
    (second : unitPlans (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_literal_plans (literal_of_unit _ first) (literal_of_unit _ second)

#print axioms UnitPacket.live
#print axioms literal_of_unit
#print axioms rh_of_unit_plans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

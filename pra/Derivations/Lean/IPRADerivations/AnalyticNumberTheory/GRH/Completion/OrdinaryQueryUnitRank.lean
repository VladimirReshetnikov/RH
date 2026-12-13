import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiteralBase

/-! In each dominating ordinary theory the singleton packet has greedy
rank exactly one. The supply and packet bounds provide the lower bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.UnitPacket

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item Exponents)
open TerminalLatticeSample (OrbitSample)
open TerminalLatticeSample.OrbitSample (accuracyAt)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open SpreadGreedyStack (score rankBody)

variable {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1}
variable {Γ : List (Fm PTm 1)} {M : PRAModel} {x : M.V}

theorem rank_one (q : OrbitSample s t) (H : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one q.M) (orbit : Γ ⊢[PRAAx] q.projectedOrbit H)
    (size : Γ ⊢[PRAAx] q.a.columns ≐ one) :
    Γ ⊢[PRAAx] q.r ≐ one := by
  let P := SpreadProjectedOrbit.numerator q.T
  let S := q.a.columns*q.projectedScale H
  let W := q.projectedMoment H
  have obs := SpreadRamifiedOrbit.observations s cutoffCoordinate t q.M (score q.T) (rankBody q.T)
    P q.a.columns q.c q.z q.f S W q.y srcF srcG large orbit
  have r := SpreadGreedyScalar.selection s cutoffCoordinate t q.M (score q.T) (rankBody q.T)
    P q.a.columns q.d q.m q.f (succ q.z) S W q.y srcF srcG large hM obs
  exact le_antisymm (le_congr (.eqRefl _) size r.andE₂.andE₂.andE₁) r.andE₂.andE₁

theorem rank (dom : dominates M x) (y : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    let s := r.movingInputs
    let t := movingOrder r.tailOrder
    ∀ (p : OrbitSample s t) (A C X : PTm 1) (c : ZT 1) (g v : Exponents),
      le one p.M ∈ theory M x → le one p.a.degree ∈ theory M x →
      ((sample p A C X c g v).r ≐ one) ∈ theory M x := by
  intro r s t p A C X c g v hM degree
  let q := sample p A C X c g v
  have tests := bounds p A C X c g v (maximal M x) degree (dom.literal_base y)
  have orbit := dom.raw_orbit y (priced p A C X c g v) level (sourcePlan p).K A tests
  have empty : Uses (theory M x) [] := by simp [Uses]
  have supply := prepend (dom.ordinary_supply y) empty
  have src := close (maximal M x) supply (r.supply_sources r.tailOrder)
  have large := close (maximal M x) supply (r.supply_large r.tailOrder)
  have lf : source s.leftModulus s.twist ∈ theory M x := src.1
  have rt : source s.rightModulus s.twist ∈ theory M x := src.2
  have use := prepend lf <| prepend rt <| prepend large <| prepend hM <| prepend orbit empty
  exact close (maximal M x) use
    (rank_one q (accuracyAt (s := s) (t := t)) (item use 0) (item use 1) (item use 2)
      (item use 3) (item use 4) (columns p A C X c g v))

#print axioms rank_one
#print axioms rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.UnitPacket

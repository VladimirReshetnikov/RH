import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySingletonAppend
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryReflectionOrder

/-! The priced sample appends every conjugate partner before the final source library.
The literal program survives that append and the full recomputation of both clocks.
The bounds are on the same clocked sample used by the ordinary packet tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLatticeSample (OrbitSample)
open TerminalLatticeSample.Pairing (companions)
open NearRowsCofinal (cutoffCoordinate)
open SpreadPacketAction (Levels)
open SpreadRamifiedBudget (accuracy)
open TerminalContext (Consistent Uses close)
open TerminalRateAccount (Exponents)

variable {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1} {Ω : Set (Fm PTm 1)}

theorem clocked_literals (p : OrbitSample s t) (L : Levels 1) (A C X : PTm 1)
    (c : ZT 1) (g v : Exponents) (max : Maximal Consistent Ω) (f : L.valid ∈ Ω)
    (hk : le one p.K ∈ Ω) (hg : le one p.a.group ∈ Ω) (hx : le one p.a.support ∈ Ω)
    (hi : lt p.i p.a.degree ∈ Ω) (hc : le one p.c ∈ Ω)
    (w : (p.d ≐ p.K*L.classes) ∈ Ω) :
    let b := TerminalJoinNearBound.base s cutoffCoordinate t
    le (num 9) b ∈ Ω → le p.f b ∈ Ω → le (pw b (num 9)) (succ p.z) ∈ Ω →
    packetBounds (clocked (p.literalSeed (accuracy b)) L p.K A C X c g v) L p.K A Ω := by
  intro b hb hf hl
  let seed := p.literalSeed (accuracy b)
  let q := clocked seed L p.K A C X c g v
  let u : OrbitSample s t := {p with rates := q.rates, b := q.b, V := q.V, spare := q.spare}
  let E := companions p.a.generator C seed.L₀ p.a.degree
  have e : q = u.extendedSeed (accuracy b) E := rfl
  change packetBounds q L p.K A Ω
  rw [e]
  exact packet_append u L A E max f hk hg hx hi hc w hb hf hl

theorem clocked_plan (p : OrbitSample s t) (L : Levels 1) (A C X : PTm 1)
    (c : ZT 1) (g v : Exponents) (max : Maximal Consistent Ω) (f : L.valid ∈ Ω)
    (hk : le one p.K ∈ Ω) (hg : le one p.a.group ∈ Ω) (hx : le one p.a.support ∈ Ω)
    (hi : lt p.i p.a.degree ∈ Ω)
    (hb : le (num 9) (TerminalJoinNearBound.base s cutoffCoordinate t) ∈ Ω) :
    packetBounds (clocked (literalPlan p L) L p.K A C X c g v) L p.K A Ω := by
  let b := TerminalJoinNearBound.base s cutoffCoordinate t
  let q := squarePlan p L
  have empty : Uses Ω [] := by simp [Uses]
  have hc : le one (p.K*L.classes) ∈ Ω :=
    close max (Γ := [L.valid,le one p.K]) (by simp [Uses,f,hk])
      (p.reflected_columns L p.K A Prf.hyp0 Prf.hyp1)
  have w : (q.d ≐ q.K*L.classes) ∈ Ω :=
    close max empty ((congrMul (.eqRefl (p.K*L.classes)) (pw_zero (succ q.z))).eqTrans
      (Common.mul_one_right _))
  exact clocked_literals q L A C X c g v max f hk hg hx hi hc w hb
    (close max empty (zero_le b)) (close max empty (le_succ_self _))

#print axioms clocked_literals
#print axioms clocked_plan

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

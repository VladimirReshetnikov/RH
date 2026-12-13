import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySingletonLiteral

/-! Construct a packet meeting every ordinary orbit test. Full retention and exponent zero let the source dimension equal the target exactly. No choice of reflection or additional estimates is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLatticeSample (OrbitSample)
open NearRowsCofinal (cutoffCoordinate)
open SpreadPacketAction (Levels)
open SpreadPacketBudget (stay links room balanced unit_test)
open TerminalContext (Consistent Uses close)

variable {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1} {Ω : Set (Fm PTm 1)}
open SpreadRamifiedBudget (accuracy)

def squarePlan (p : OrbitSample s t) (L : Levels 1) : OrbitSample s t :=
  let b := TerminalJoinNearBound.base s cutoffCoordinate t
  {p with c := p.K*L.classes
          f := zero
          z := pw b (num 9)}

def literalPlan (p : OrbitSample s t) (L : Levels 1) :=
  let b := TerminalJoinNearBound.base s cutoffCoordinate t
  (squarePlan p L).literalSeed (accuracy b)

theorem constructed_packet (p : OrbitSample s t) (L : Levels 1) (R : PTm 1)
    (max : Maximal Consistent Ω) (f : L.valid ∈ Ω)
    (hk : le one p.K ∈ Ω) (hg : le one p.a.group ∈ Ω) (hx : le one p.a.support ∈ Ω)
    (hi : lt p.i p.a.degree ∈ Ω)
    (hb : le (num 9) (TerminalJoinNearBound.base s cutoffCoordinate t) ∈ Ω) :
    packetBounds (literalPlan p L) L p.K R Ω := by
  let b := TerminalJoinNearBound.base s cutoffCoordinate t
  let q := squarePlan p L
  have empty : Uses Ω [] := by simp [Uses]
  have hc : le one (p.K*L.classes) ∈ Ω :=
    close max (Γ := [L.valid,le one p.K]) (by simp [Uses,f,hk])
      (p.reflected_columns L p.K R Prf.hyp0 Prf.hyp1)
  have w : (q.d ≐ q.K*L.classes) ∈ Ω :=
    close max empty ((congrMul (.eqRefl (p.K*L.classes)) (pw_zero (succ q.z))).eqTrans
      (Common.mul_one_right _))
  exact packet_of_literals q L R max f hk hg hx hi hc w hb
    (close max empty (zero_le b)) (close max empty (le_succ_self _))

#print axioms constructed_packet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitEntryEstimates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionExactError

/-! Compute the signed discrepancy table itself from the packets. The block identity is automatic at the scale supplied by the source guards. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadPacketAction (Levels sourceOperator)
open SpreadPacketProjection (exact_error)
open SpreadProjectedOrbit (remainders amplitudes principal packet)
open SpreadRamifiedBudget (accuracy)
open TerminalContext (Consistent Uses close)

variable {Γ : List (Fm PTm 1)} {Ω : Set (Fm PTm 1)} {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

def discrepancy (L : Levels 1) (index v : PTm 2) (J H b : PTm 1) :=
  let u := p.residue L
  let k := accuracy b*accuracy b
  remainders (amplitudes u.ambientPacket index) (principal (sourceOperator v)) (J+H) p.d k k
    (packet u.R p.d u.inner) (pairT p.d (p.sourceKey L))

theorem discrepancy_formula (L : Levels 1) (index v : PTm 2) (J H b : PTm 1)
    (hb : Γ ⊢[PRAAx] le (num 9) b) :
    Γ ⊢[PRAAx] p.blockFormula L index v (p.discrepancy L index v J H b) J H b := by
  have a : Γ ⊢[PRAAx] le one b := le_trans (by ipra_pos) hb
  have h : Γ ⊢[PRAAx] le one (accuracy b) :=
    Common.one_le_mul _ _ (Common.one_le_mul (num 8) b (by ipra_pos) a) a
  exact exact_error _ _ _ _ _ _ _ (Common.one_le_mul _ _ h h)

theorem discrepancy_mem (L : Levels 1) (index v : PTm 2) (J H : PTm 1)
    (max : Maximal Consistent Ω)
    (srcF : source s.leftModulus s.twist ∈ Ω) (srcG : source s.rightModulus s.twist ∈ Ω)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ Ω) :
    let b := TerminalJoinNearBound.base s cutoffCoordinate t
    p.blockFormula L index v (p.discrepancy L index v J H b) J H b ∈ Ω := by
  let Δ := [source s.leftModulus s.twist,source s.rightModulus s.twist,
    le (cutoffWithPlaces s t) cutoffCoordinate]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  exact close max (Γ := Δ) (by simp [Δ,Uses,srcF,srcG,large])
    (p.discrepancy_formula L index v J H _
      (nine (s := s) (t := t) (get 0) (get 1) (get 2)))

#print axioms discrepancy_formula
#print axioms discrepancy_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

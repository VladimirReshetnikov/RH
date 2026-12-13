import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairNormal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleConfigure
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCofinalCharges

/-! Construct the sample from the cofinal source, a conjugation polynomial, and a fixed comparison matrix. Assess the remaining readings after setting the mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1260000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open TerminalJoinNearBound (farCutoff)
open TerminalContext (Consistent)

/-- Either test the proposed conjugation directly or locate it in a split presentation. -/
def identifies {s : Inputs} {t : PTm 1} (p : OrbitSample s t) (C : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  Pairing.certified p.a.generator C p.a.degree p.i ∈ Ω ∨
    ∃ A Q : PTm 1, C = Pairing.generatorImage p A Q ∧ Pairing.split p.a.generator A p.a.degree Q p.i ∈ Ω

theorem partners_of_identification {s : Inputs} {t : PTm 1} {Ω : Set (Fm PTm 1)}
    (max : Maximal Consistent Ω) (p : OrbitSample s t) (C X : PTm 1) (id : identifies p C Ω) :
    let q := p.configure C X
    lt q.i q.a.degree ∈ Ω → fieldInput q.data q.L q.r ∈ Ω → q.partners Ω := by
  rcases id with h | ⟨A,Q,rfl,h⟩
  · exact p.partners_ready C X max h
  · intro q hi field
    exact Pairing.normal_partners (p.allocated (Pairing.generatorImage p A Q) X) A Q p.L₀ max hi h field

structure Calibrated (s : Inputs) (t : PTm 1) (Ω : Set (Fm PTm 1)) where
  p : OrbitSample s t
  C : PTm 1
  X : PTm 1
  word : PTm 1
  base : PTm 1
  prime : PTm 1
  h : PTm 1
  k : PTm 1
  base_pos : le one base ∈ Ω
  prime_large : le (farCutoff s cutoffCoordinate t) prime ∈ Ω
  ratio : le h (two*k) ∈ Ω
  conjugation : identifies p C Ω
  minor : (p.configure C X).tracks word X ∈ Ω
  tests : Readings s t Ω (p.configure C X) (TerminalGainCofinalSource.data s cutoffCoordinate t base prime) h k

theorem realize {s : Inputs} {t : PTm 1} {Ω : Set (Fm PTm 1)}
    (r : Calibrated s t Ω) (max : Maximal Consistent Ω)
    (srcF : source s.leftModulus s.twist ∈ Ω) (srcG : source s.rightModulus s.twist ∈ Ω)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ Ω) :
    Nonempty (Realization s t Ω) := by
  have pay := TerminalCofinalCharges.member max s cutoffCoordinate t r.base r.prime r.h r.k
    srcF srcG large r.base_pos r.prime_large r.ratio
  have cap := r.tests.inverse_ready max r.word r.X (r.p.price_ready r.C r.X) r.minor
  have conjugates := partners_of_identification max r.p r.C r.X r.conjugation r.tests.label r.tests.field
  exact ⟨⟨r.p.configure r.C r.X, TerminalGainCofinalSource.data s cutoffCoordinate t r.base r.prime, r.h, r.k,
    r.tests, pay, cap, conjugates⟩⟩

#print axioms partners_of_identification
#print axioms realize

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitPilot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairCertified
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRealization

/-! Append the conjugate scalar programs before pricing the inverse, then request the grid. The earlier height parameter becomes an optional additional allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalOriginalPrimeExponent (SourceData)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalContext (Uses Consistent close shape_of_rows identity_of_entries)

variable {Γ : List (Fm PTm 1)}

variable {s : Inputs} {t : PTm 1} {Ω : Set (Fm PTm 1)}

namespace OrbitSample

variable (p : OrbitSample s t) (C X : PTm 1)

def allocated : OrbitSample s t :=
  {p with V := (Pairing.doubled p C p.L₀).price X + p.V}

def configure : OrbitSample s t :=
  Pairing.equipped (p.allocated C X) C p.L₀

theorem price_ready : Γ ⊢[PRAAx] le ((p.configure C X).price X) (p.configure C X).V :=
  le_add_right _ _

theorem partners_ready (max : Maximal Consistent Ω)
    (certificate : Pairing.certified p.a.generator C p.a.degree p.i ∈ Ω) :
    let q := p.configure C X
    lt q.i q.a.degree ∈ Ω → fieldInput q.data q.L q.r ∈ Ω → q.partners Ω := by
  intro q hi field
  exact Pairing.equipped_partners (p.allocated C X) C p.L₀ max hi certificate field

end OrbitSample

private theorem carry {a : Fm PTm 1} (ha : a ∈ Ω) (h : Uses Ω Γ) : Uses Ω (a :: Γ) := by
  simpa only [Uses,List.forall_mem_cons] using And.intro ha h

private theorem atIndex (_ : Uses Ω Γ) (i : Fin Γ.length) : Γ ⊢[PRAAx] Γ.get i :=
  .hyp (List.get_mem _ _)

theorem Readings.inverse_ready {p : OrbitSample s t} {o : SourceData} {h k : PTm 1}
    (r : Readings s t Ω p o h k) (max : Maximal Consistent Ω)
    (u X : PTm 1) (enough : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (p.price X) p.V)
    (tracks : p.tracks u X ∈ Ω) :
    le (heightAt p.data p.L p.r (referenceAt p.data p.L p.r p.u p.i)) p.V ∈ Ω := by
  have empty : Uses Ω [] := by simp [Uses]
  have sq := shape_of_rows max _ _ _ r.rows r.cols
  have iso := identity_of_entries max _ _ r.orth
  have hv : le one p.a.columns ∈ Ω := close max (carry r.orbit empty) Prf.hyp0.andE₁
  have use := carry r.cellIndex <| carry r.occupied <| carry hv <| carry r.support <| carry r.label <|
    carry sq <| carry iso <| carry r.field <| carry tracks <| carry (close max empty enough) empty
  have read := atIndex use
  exact close max use (le_trans (p.height_ready u X (read 0) (read 1) (read 2) (read 3)
    (read 4) (read 5) (read 6) (read 7) (read 8)) (read 9))

#print axioms OrbitSample.price_ready
#print axioms OrbitSample.partners_ready
#print axioms Readings.inverse_ready

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

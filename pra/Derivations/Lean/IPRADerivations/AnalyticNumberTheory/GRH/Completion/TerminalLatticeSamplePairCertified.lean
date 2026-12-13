import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairCalibration

/-! A certified generator image suffices for all the scalar partners
of the orbit. The only extra conditions on the field are one
remainder check and one distance check at a fixed mesh. Neither
condition uses the list of scalars or any determinant data. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalContext (Uses Consistent close)

variable {s : Inputs} {t : PTm 1} {Ω : Set (Fm PTm 1)}
variable (p : OrbitSample s t) (C L : PTm 1)

def extra := mesh p.a.generator C p.a.degree (precision (doubled p C L) C L)

def equipped : OrbitSample s t :=
  prepared {p with spare := p.spare + extra p C L} C L

theorem equipped_mesh {Γ : List (Fm PTm 1)} :
    let q := equipped p C L
    Γ ⊢[PRAAx] le (mesh q.a.generator C q.a.degree (precision q C L)) q.u :=
  le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) (le_add_left _ _)

theorem equipped_partners (max : Maximal Consistent Ω)
    (hi : lt p.i p.a.degree ∈ Ω)
    (h : certified p.a.generator C p.a.degree p.i ∈ Ω) :
    let q := equipped p C L
    fieldInput q.data q.L q.r ∈ Ω → q.partners Ω := by
  intro q field
  have use : Uses Ω [lt p.i p.a.degree, certified p.a.generator C p.a.degree p.i,
      fieldInput q.data q.L q.r] := by simp [Uses,hi,h,field]
  refine prepared_partners {p with spare := p.spare + extra p C L} C L max hi field ?_
  exact close max use (arbitrary_precision q.a.generator C q.a.degree q.u q.i (precision q C L)
    Prf.hyp0 (source_of_field q.data q.L q.r Prf.hyp2).andE₂.andE₂
    Prf.hyp1 (Common.one_le_succ _) (equipped_mesh p C L))

#print axioms equipped_mesh
#print axioms equipped_partners

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

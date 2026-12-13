import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairSelector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairCertified

/-! For a full separated system of field endomorphisms the
conjugating element is computed. Its choice precedes the
determinant and works for an arbitrary list of scalar entries. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalContext (Uses Consistent close)

variable {s : Inputs} {t : PTm 1} {Ω : Set (Fm PTm 1)}
variable (p : OrbitSample s t) (A Q L : PTm 1)

def generatorImage := choose p.a.generator A p.a.degree Q p.i
def normal : OrbitSample s t := equipped p (generatorImage p A Q) L

theorem normal_partners (max : Maximal Consistent Ω)
    (hi : lt p.i p.a.degree ∈ Ω)
    (h : split p.a.generator A p.a.degree Q p.i ∈ Ω) :
    let q := normal p A Q L
    fieldInput q.data q.L q.r ∈ Ω → q.partners Ω := by
  intro q field
  let C := generatorImage p A Q
  have use : Uses Ω [lt p.i p.a.degree, split p.a.generator A p.a.degree Q p.i,
      fieldInput q.data q.L q.r] := by simp [Uses,hi,h,field]
  have rank := (source_of_field q.data q.L q.r
    (Γ := [lt p.i p.a.degree, split p.a.generator A p.a.degree Q p.i,
      fieldInput q.data q.L q.r]) Prf.hyp2).andE₂.andE₂
  have e := selected p.a.generator A p.a.degree Q p.i Prf.hyp0 rank Prf.hyp1
  refine prepared_partners {p with spare := p.spare + extra p C L} C L max hi field ?_
  exact close max use (from_observation q.a.generator C q.a.degree q.u q.i (precision q C L)
    (stage p.a.generator A p.a.degree Q) Prf.hyp0 rank e
    (Common.one_le_succ _) (equipped_mesh p C L))

#print axioms normal_partners

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

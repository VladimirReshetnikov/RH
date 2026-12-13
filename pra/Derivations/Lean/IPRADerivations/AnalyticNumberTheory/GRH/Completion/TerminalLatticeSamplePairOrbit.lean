import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairAddress
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitChecks

/-! Apply the scalar pairing calculation to a requested orbit.
An arbitrary original list can be retained at its original
addresses. Compute the second block first, then add the common
pairing demand to the spare mesh before starting the orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalContext (Uses Consistent close)

variable {s : Inputs} {t : PTm 1} {Ω : Set (Fm PTm 1)}
variable (p : OrbitSample s t) (C L : PTm 1)

def precision := budget p.a.generator C L p.a.degree p.den

theorem supplies (max : Maximal Consistent Ω)
    (hi : lt p.i p.a.degree ∈ Ω) (field : fieldInput p.data p.L p.r ∈ Ω)
    (ha : (p.L₀ ≐ expanded p.a.generator C L p.a.degree) ∈ Ω)
    (hu : le (precision p C L) p.u ∈ Ω)
    (hc : conjugates p.a.generator C p.a.degree p.u p.i (precision p C L) ∈ Ω) :
    p.partners Ω := by
  intro j hj
  let Δ := [lt p.i p.a.degree, fieldInput p.data p.L p.r,
    p.L₀ ≐ expanded p.a.generator C L p.a.degree, le (precision p C L) p.u,
    conjugates p.a.generator C p.a.degree p.u p.i (precision p C L), lt j (length p.L₀)]
  have use : Uses Ω Δ := by simp [Uses,Δ,hi,field,ha,hu,hc,hj]
  have get (k : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get k := .hyp (List.get_mem _ _)
  have rank := (source_of_field p.data p.L p.r (get 1)).andE₂.andE₂
  have d : Δ ⊢[PRAAx] le one p.den :=
    paired_positive p.B p.a.group p.a.support p.prec
      (le_trans (Common.one_le_succ _) (le_add_right _ _))
  have a := address p.a.generator C L p.L₀ p.a.degree p.N p.u p.i p.den j
    (get 0) rank d (get 3) (get 4) (get 2) (get 5)
  exact ⟨mate L j,close max use a.andE₁,close max use a.andE₂⟩

def doubled : OrbitSample s t :=
  { p with L₀ := expanded p.a.generator C L p.a.degree }

def prepared : OrbitSample s t :=
  { doubled p C L with spare := p.spare + precision (doubled p C L) C L }

theorem ready {Γ : List (Fm PTm 1)} :
    Γ ⊢[PRAAx] le (precision (prepared p C L) C L) (prepared p C L).u :=
  le_trans (le_add_left _ _) (le_add_left _ _)

theorem prepared_partners (max : Maximal Consistent Ω) :
    let q := prepared p C L
    lt q.i q.a.degree ∈ Ω → fieldInput q.data q.L q.r ∈ Ω →
    conjugates q.a.generator C q.a.degree q.u q.i (precision q C L) ∈ Ω →
    q.partners Ω := by
  intro q hi field hc
  have e : Uses Ω [] := by simp [Uses]
  exact supplies q C L max hi field (close max e (.eqRefl _)) (close max e (ready p C L)) hc

#print axioms supplies
#print axioms ready
#print axioms prepared_partners

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

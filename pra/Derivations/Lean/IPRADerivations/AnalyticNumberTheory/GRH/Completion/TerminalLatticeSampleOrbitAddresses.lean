import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitRegular
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitUnfolding

/-! Use seed address identities to discharge the subgroup covariance tests on a regular sample. When the source translates permute the columns, no separate Gaussian identities or coisometry tests are needed on the Bessel side. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open GaussianRationalRowElimination (shape)
open SpreadInducedAction (coisometry)
open SpreadPacketAction (Levels addresses sourceOperator covariance_of_addresses)
open SpreadProjectedOrbit (covariance arithmetic expansion amplitudes principal packet
  arithmetic_of_expansion)
open SpreadRamifiedBudget (accuracy)
open SpreadRestriction (inclusion)
open TerminalContext (Consistent Uses close)

variable {Γ : List (Fm PTm 1)} {Ω : Set (Fm PTm 1)}
variable {s : Inputs} {t : PTm 1} (p : OrbitSample s t) (L : Levels 1)

def sourceKey := pairT p.d (p.residue L).inner

def addressTest (index v w : PTm 2) (g : PTm 1) :=
  let y := (p.residue L).inner
  inclusion v w p.d p.d (pairT g y) ⋏ inclusion w v p.d p.d (pairT g y) ⋏
    addresses p.P residueRows v L.classes p.d (inst2 index g y) g y

theorem address_covariance (index v w : PTm 2) (g : PTm 1)
    (f : Γ ⊢[PRAAx] L.valid) (hv : Γ ⊢[PRAAx] le one p.a.columns)
    (sq : Γ ⊢[PRAAx] shape p.Q p.a.columns (p.residue L).R)
    (iso : Γ ⊢[PRAAx] coisometry p.Q p.a.columns (p.residue L).R)
    (e : Γ ⊢[PRAAx] p.addressTest L index v w g) :
    let u := p.residue L
    Γ ⊢[PRAAx] covariance u.ambientPacket index (sourceOperator v) u.R p.d u.inner (p.sourceKey L) g := by
  let u := p.residue L
  exact covariance_of_addresses p.P residueRows index v w frontReader u.K L.classes p.d g u.inner
    u.block_read (u.block_positive hv sq iso) (p.residue_laws L f).andE₁ e.andE₂.andE₂ e.andE₁ e.andE₂.andE₁

theorem address_covariance_mem (index v w : PTm 2) (g : PTm 1)
    (max : Maximal Consistent Ω)
    (f : L.valid ∈ Ω) (hv : le one p.a.columns ∈ Ω)
    (sq : shape p.Q p.a.columns (p.residue L).R ∈ Ω)
    (iso : coisometry p.Q p.a.columns (p.residue L).R ∈ Ω)
    (e : p.addressTest L index v w g ∈ Ω) :
    let u := p.residue L
    covariance u.ambientPacket index (sourceOperator v) u.R p.d u.inner (p.sourceKey L) g ∈ Ω := by
  let Δ := [L.valid,le one p.a.columns,shape p.Q p.a.columns (p.residue L).R,
    coisometry p.Q p.a.columns (p.residue L).R,p.addressTest L index v w g]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  exact close max (Γ := Δ) (by simp [Δ,Uses,f,hv,sq,iso,e])
    (p.address_covariance L index v w g (get 0) (get 1) (get 2) (get 3) (get 4))

def blockFormula (index v : PTm 2) (E J H b : PTm 1) :=
  let u := p.residue L
  expansion (amplitudes u.ambientPacket index) (principal (sourceOperator v)) E (J+H) p.d
    (accuracy b*accuracy b) (packet u.R p.d u.inner) (pairT p.d (p.sourceKey L))

theorem expansion_mem (index v : PTm 2) (E J H b : PTm 1)
    (max : Maximal Consistent Ω)
    (e : p.blockFormula L index v E J H b ∈ Ω) (h : SpreadProjectedOrbit.unscaled E J H p.d b ∈ Ω) :
    let u := p.residue L
    arithmetic u.ambientPacket index (sourceOperator v) u.R J H p.d u.inner b (p.sourceKey L) ∈ Ω := by
  let u := p.residue L
  let Δ := [p.blockFormula L index v E J H b,SpreadProjectedOrbit.unscaled E J H p.d b]
  exact close max (Γ := Δ) (by simp [Δ,Uses,e,h])
    (arithmetic_of_expansion u.ambientPacket index (sourceOperator v) u.R J H p.d u.inner b
      (p.sourceKey L) E Prf.hyp0 Prf.hyp1)

#print axioms address_covariance
#print axioms address_covariance_mem
#print axioms expansion_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

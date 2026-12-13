import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitAddresses
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitReflectedLinks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetIdentity

/-! Use the singleton source action on any reflected residue packet. The actual shifted packet addresses, permutation inclusions and covariance are all derived from the residue law. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadPacketAction (Levels sourceOperator)
open SpreadPacketBudget (stay inverse fixed_at)
open SpreadProjectedOrbit (covariance)
open TerminalContext (Consistent Uses close)

variable {Γ : List (Fm PTm 1)} {Ω : Set (Fm PTm 1)}
variable {s : Inputs} {t : PTm 1} (p : OrbitSample s t) (L : Levels 1)

theorem singleton_addresses (g : PTm 1) (f : Γ ⊢[PRAAx] L.valid) :
    Γ ⊢[PRAAx] p.addressTest L zero stay stay g :=
  .andI (inverse _ _) (.andI (inverse _ _) (fixed_at _ _ _ _ _ _ (p.residue_laws L f).andE₁))

theorem singleton_mem (g : PTm 1) (max : Maximal Consistent Ω) (f : L.valid ∈ Ω) :
    p.addressTest L zero stay stay g ∈ Ω :=
  close max (Γ := [L.valid]) (by simp [Uses,f]) (p.singleton_addresses L g Prf.hyp0)

theorem singleton_covariance (D A g : PTm 1) (max : Maximal Consistent Ω)
    (f : L.valid ∈ Ω) (hd : le one D ∈ Ω) (h : le D p.K ∈ Ω) :
    let u := p.reflectedSample L D A
    covariance u.ambientPacket zero (sourceOperator stay) u.R u.d u.inner (pairT u.d u.inner) g ∈ Ω := by
  intro u
  let r := p.reflected L D A
  let Δ := [L.valid,le one D,le D p.K]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  have ok : Uses Ω Δ := by simp [Δ,Uses,f,hd,h]
  exact r.address_covariance_mem L zero stay stay g max f
    (close max ok (p.reflected_columns L D A (get 0) (get 1)))
    (close max ok (p.reflected_shape L D A))
    (close max ok (p.reflected_rows L D A (get 1) (get 2)))
    (r.singleton_mem L g max f)

#print axioms singleton_addresses
#print axioms singleton_mem
#print axioms singleton_covariance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

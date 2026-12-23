import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitOrbitAddresses

/-! # Orbit representatives and transport of data

Any eligible site in the orbit suffices. There is no bound on the
power witnessing eligibility. The selected site is a fixed point
and can supply one payload to all sites in its orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues.UnitOrbit

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem least_on_orbit (f : PTm 2) (x i : PTm n) {D a s : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) (good : Γ ⊢[PRAAx] inst2 f (site D a s i) x ≐ zero) :
    let u := rep f D a x s
    Γ ⊢[PRAAx] inst2 f u x ≐ zero ⋏ le u (site D a s i) := by
  intro u
  let t := site D a s i
  have ht := site_lt i hD cop hs
  have start : Γ ⊢[PRAAx] site D a t zero ≐ t := by
    unfold site
    ipra_rw [pw_zero,unit_action_one hD ht] using [subst_unitAction,subst_entry]
  have win := least_zero f x hD cop ht (zero_le _) ((congrInst2 f start (.eqRefl _)).eqTrans good)
  have same := rep_power f x i hD cop hs
  exact .andI ((congrInst2 f same.eqSymm (.eqRefl _)).eqTrans win.andE₁) (le_congr same start win.andE₂)

theorem idempotent (f : PTm 2) (x : PTm n) {D a s : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let t := rep f D a x s
    Γ ⊢[PRAAx] rep f D a x t ≐ t := by
  intro t
  have same := (rep_spec f x hD cop hs).andE₂.andE₁
  refine Prf.eqTrans ?_ (rep_power f x (index f D a x s) hD cop hs)
  change Γ ⊢[PRAAx] rep f D a x (rep f D a x s) ≐ _
  ipra_rw [same] using [subst_rep]

#print axioms least_on_orbit
#print axioms idempotent

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues.UnitOrbit

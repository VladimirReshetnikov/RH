import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitOrbitScore
import IPRADerivations.Foundations.PeriodicMinimum

/-! # Changing the starting point of an orbit search

Euler's theorem closes the search after φ(D) steps. Moving the
initial site by the unit rotates the scores and preserves the
chosen representative. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues.UnitOrbit

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)
open LeanProofs.IPRA.Foundations.PeriodicMinimum (cyclic_shift)
open Totient (phi totBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem endpoint (f : PTm 2) (x : PTm n) {D a s : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] inst2 (score f) (phi D) (args D a x s) ≐ inst2 (score f) zero (args D a x s) := by
  have e := Division.rem_mul_congr_all (Euler.euler_at cop (Common.pos_of_one_le hD))
    (Prf.eqRefl (rem (label D s) D))
  have wrap : Γ ⊢[PRAAx] site D a s (phi D) ≐ site D a s zero := by
    unfold site
    ipra_rw [pw_zero] using [subst_unitAction,subst_entry]
    exact (unit_action_at _ _ _ hs).eqTrans
      ((congrAp2 (sumF (sgB totBody)) e (.eqRefl _)).eqTrans (unit_action_at _ _ _ hs).eqSymm)
  ipra_rw [score_at,score_at,wrap] using [subst_cost]

theorem step (j : PTm n) {D a s : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] site D a (entry (unitAction D a) s) j ≐ site D a s (succ j) :=
  unit_action_compose hD hs (unit_action_of_coprime hD cop hs) (rem_of_eq (pw_succ a j).eqSymm)

theorem shift_rep (f : PTm 2) (x : PTm n) {D a s : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] rep f D a x (entry (unitAction D a) s) ≐ rep f D a x s := by
  have ht := (unit_action_of_coprime hD cop hs).andE₁
  refine rem_of_eq (Prf.eqSymm (cyclic_shift (score f) (Order.phi_positive hD)
    (endpoint f x hD cop hs) (endpoint f x hD cop ht) ?_))
  ipra_enter [_hi] with [hD,hs] using [subst_args,subst_entry,subst_unitAction,phi,subst_ap2]
  ipra_scope j sh Δ
  ipra_rw [score_at,score_at,step j hD (shift_coprime cop).wk hs] using [subst_cost]

#print axioms endpoint
#print axioms step
#print axioms shift_rep

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues.UnitOrbit

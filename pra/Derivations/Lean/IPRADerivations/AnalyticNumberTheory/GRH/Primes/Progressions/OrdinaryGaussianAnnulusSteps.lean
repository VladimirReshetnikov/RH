import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianRates
import IPRADerivations.Foundations.FiniteAvoidance

/-! Each gap enters the upper set at most once as the inverse
radius increases. Count a transition only at its first upper
endpoint, so the choice works even at exact threshold ties. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates.Annulus

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteAvoidance
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b A j N p i : PTm n}

def hit (A a : PTm n) := eqb (monus A a) zero

def step (A a b : PTm n) := monus (hit A b) (hit A a)

ipra_subst hit
ipra_subst step [subst_hit]

theorem on (h : Γ ⊢[PRAAx] le A a) : Γ ⊢[PRAAx] hit A a ≐ one :=
  eqb_of_eq h

theorem off (h : Γ ⊢[PRAAx] lt a A) : Γ ⊢[PRAAx] hit A a ≐ zero :=
  eqb_of_ne (.impI (not_succ_le_self a _ (le_trans h.wk Prf.hyp0)))

theorem bit (A a : PTm n) : Γ ⊢[PRAAx] (hit A a ≐ zero) ⋎ (hit A a ≐ one) := by
  ipra_rcases lt_or_le a A as h | h
  · exact .orI₁ (off h)
  · exact .orI₂ (on h)

theorem rises (A : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] hit A a + sg (step A a b) ≐ hit A b := by
  unfold step
  ipra_rcases lt_or_le a A as w | w with [h]
  · ipra_rw [off w,monus_zero,zero_add]
    ipra_rcases bit A b as u | u
    · ipra_rw [u,sg_zero]
    · ipra_rw [u,sg_succ]
  · ipra_rw [on w,on (le_trans w h),monus_self,sg_zero,add_zero]

theorem split (h : Γ ⊢[PRAAx] step A a b ≐ zero) :
    Γ ⊢[PRAAx] le A a ⋎ lt b A := by
  unfold step at h
  ipra_rcases lt_or_le a A as u | u with [h]
  · ipra_rcases lt_or_le b A as v | v with [h,u]
    · exact .orI₂ v
    · ipra_rw [off u,on v,monus_zero] at h
      exact .botE _ (succ_ne_zero' _ h)
  · exact .orI₁ u

#print axioms rises
#print axioms split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates.Annulus

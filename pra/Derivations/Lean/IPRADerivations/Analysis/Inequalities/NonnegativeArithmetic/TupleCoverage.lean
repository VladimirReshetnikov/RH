import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Foundations.PowerTactics

/-! # Counting words with an allowed alphabet and a marked letter

Two independent estimates bound the discarded words. The shortfall from
the full alphabet accumulates at most linearly in the number of places.
The words avoiding every marked letter lose a factor of two per block. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.Analysis.TupleCoverage

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem extend (p D A E i : PTm n) (upper : Γ ⊢[PRAAx] le A D)
    (lower : Γ ⊢[PRAAx] le (p*D) (p*A+E*D))
    (ih : Γ ⊢[PRAAx] le (p*pw D i) (p*pw A i+i*E*pw D i)) :
    Γ ⊢[PRAAx] le (p*pw D (succ i)) (p*pw A (succ i)+succ i*E*pw D (succ i)) := by
  have bound := pw_le_pw i upper
  ipra_rw* [pw_succ]
  ipra_le 𝔞 D*sl ih + 𝔞 (pw A i)*sl lower + 𝔞 E*𝔞 D*sl bound

theorem shortfall (p D A E s : PTm n) (upper : Γ ⊢[PRAAx] le A D)
    (lower : Γ ⊢[PRAAx] le (p*D) (p*A+E*D)) :
    Γ ⊢[PRAAx] le (p*pw D s) (p*pw A s+s*E*pw D s) := by
  ipra_induct_upto s
  · ipra_rw [pw_zero,pw_zero]
    ipra_le!
  · ipra_step [ih,hi] with [lower,upper]
    exact extend _ _ _ _ _ upper lower ih

private theorem decay_step (C D t i : PTm n)
    (upper : Γ ⊢[PRAAx] le C D)
    (gap : Γ ⊢[PRAAx] le (t*C+D) (t*D))
    (ih : Γ ⊢[PRAAx] le ((t+i)*pw C i) (t*pw D i)) :
    Γ ⊢[PRAAx] le ((t+succ i)*pw C (succ i)) (t*pw D (succ i)) := by
  ipra_rw* [pw_succ]
  ipra_le 𝔞 D*sl ih + 𝔞 (pw C i)*(sl gap + (𝔞 i+1)*sl upper)

private theorem decay (C D t i : PTm n)
    (upper : Γ ⊢[PRAAx] le C D) (gap : Γ ⊢[PRAAx] le (t*C+D) (t*D)) :
    Γ ⊢[PRAAx] le ((t+i)*pw C i) (t*pw D i) := by
  ipra_induct_upto i
  · ipra_rw [pw_zero,pw_zero]
    ipra_le!
  · ipra_step [ih,hi] with [upper,gap]
    exact decay_step _ _ _ _ upper gap ih

theorem half (C D t : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (upper : Γ ⊢[PRAAx] le C D) (gap : Γ ⊢[PRAAx] le (t*C+D) (t*D)) :
    Γ ⊢[PRAAx] le (two*pw C t) (pw D t) := by
  have h := decay C D t t upper gap
  refine Common.mul_cancel_le ht ?_
  ipra_le sl h

theorem rare (C D K t u s : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (upper : Γ ⊢[PRAAx] le C D) (gap : Γ ⊢[PRAAx] le (t*C+D) (t*D))
    (scale : Γ ⊢[PRAAx] le K (pw two u))
    (places : Γ ⊢[PRAAx] le (t*u) s) :
    Γ ⊢[PRAAx] le (K*pw C s) (pw D s) := by
  have b := pw_le_pw u (half C D t ht upper gap)
  ipra_rw [pw_mul_bases] at b
  ipra_rw* [pw_pow] at b
  have e := eq_add_of_le places
  ipra_rw [e]
  ipra_rw* [pw_add]
  have c := pw_le_pw (monus s (t*u)) upper
  ipra_le 𝔞 (pw C (t*u))*𝔞 (pw C (monus s (t*u)))*sl scale +
    𝔞 (pw C (monus s (t*u)))*sl b + 𝔞 (pw D (t*u))*sl c

/-- If at least A^s − C^s words are retained, the discarded set has
density at most 2/K. The two losses each contribute at most 1/K. -/
theorem discarded (p D A C E K t u s r R : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (ht : Γ ⊢[PRAAx] le one t)
    (ha : Γ ⊢[PRAAx] le A D) (hc : Γ ⊢[PRAAx] le C D)
    (lower : Γ ⊢[PRAAx] le (p*D) (p*A+E*D))
    (gap : Γ ⊢[PRAAx] le (t*C+D) (t*D))
    (level : Γ ⊢[PRAAx] le (K*s*E) p)
    (scale : Γ ⊢[PRAAx] le K (pw two u)) (places : Γ ⊢[PRAAx] le (t*u) s)
    (cover : Γ ⊢[PRAAx] le (pw A s) (r + pw C s))
    (mass : Γ ⊢[PRAAx] le (R+r) (pw D s)) :
    Γ ⊢[PRAAx] le (K*R) (pw D s*two) := by
  have h := shortfall p D A E s ha lower
  have b := rare _ _ _ _ _ _ ht hc gap scale places
  refine Common.mul_cancel_le hp ?_
  ipra_le 𝔞 K*sl h + 𝔞 p*sl b + 𝔞 (pw D s)*sl level +
    𝔞 p*𝔞 K*(sl cover + sl mass)

#print axioms shortfall
#print axioms half
#print axioms rare
#print axioms discarded

end LeanProofs.IPRA.Analysis.TupleCoverage

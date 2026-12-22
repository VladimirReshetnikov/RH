import IPRADerivations.AnalyticNumberTheory.Primes.Progressions.BrunElementary
import IPRADerivations.Foundations.NaturalMinimum
import IPRADerivations.Core.Division

/-! # A finite cutoff for powers in an arithmetic progression

The quotient `T = ⌊(N−1)/p⌋` has `p T ≤ N−1`, but the next multiple
already reaches `N`. For `p ≥ 2` and any positive stride `u` the power
`p^(1+uT)` also reaches `N`. A shorter table pays only for its own
length. The coverage statement includes `N = 0`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PowerCutoff

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.BrunElementary (succ_le_two_pow)
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel (meet_le_right)
open LeanProofs.IPRA.Foundations.NaturalMinimum (minimum)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def cutoff (N p : PTm k) := quo (monus N one) p
ipra_subst cutoff [quo,subst_ap2]

theorem prefix_le (N p r : PTm k) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le (p*minimum r (cutoff N p)) (monus N one) :=
  le_trans (mul_le_mul_left p (meet_le_right r (cutoff N p)))
    (Division.mul_quo_le (Common.pos_of_one_le hp))

theorem prefix_lt (N p r : PTm k) (hp : Γ ⊢[PRAAx] le one p) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (p*minimum r (cutoff N p)) N :=
  lt_of_le_of_lt (prefix_le N p r hp) (Common.monus_succ_lt N zero hN)

theorem cutoff_zero {N p : PTm k} (hp : Γ ⊢[PRAAx] le one p) (small : Γ ⊢[PRAAx] le N p) :
    Γ ⊢[PRAAx] cutoff N p ≐ zero :=
  (Division.div_mod_of_lt (Common.pos_of_one_le hp)
    (lt_of_le_of_lt (Order.monus_le_of_le_add (le_trans small (Common.le_add_monus p one)))
      (Common.monus_succ_lt p zero hp))).andE₁

theorem next_multiple (N p : PTm k) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le N (p*succ (cutoff N p)) := by
  have low : Γ ⊢[PRAAx] le N (succ (monus N one)) :=
    le_congr (.eqRefl _) (by ipra_ring) (Common.le_add_monus N one)
  exact le_trans low (Division.lt_mul_succ_quo (Common.pos_of_one_le hp))

theorem next_le_power (p u T : PTm k) (hp : Γ ⊢[PRAAx] le two p)
    (hu : Γ ⊢[PRAAx] le one u) :
    Γ ⊢[PRAAx] le (p*succ T) (pw p (succ (u*T))) := by
  have exp := le_congr (one_mul T) (.eqRefl _) (mul_le_mul_right T hu)
  have growth := le_trans (Common.succ_le_succ exp)
    (le_trans (succ_le_two_pow (u*T)) (pw_le_pw _ hp))
  exact le_congr (mul_comm _ _) (pw_succ p _).eqSymm (mul_le_mul_right p growth)

theorem covers (N p u : PTm k) (hp : Γ ⊢[PRAAx] le two p) (hu : Γ ⊢[PRAAx] le one u) :
    Γ ⊢[PRAAx] le N (pw p (succ (u*cutoff N p))) :=
  le_trans (next_multiple N p (le_trans Common.one_le_two hp)) (next_le_power p u _ hp hu)

#print axioms prefix_le
#print axioms prefix_lt
#print axioms cutoff_zero
#print axioms next_multiple
#print axioms next_le_power
#print axioms covers

end LeanProofs.IPRA.Foundations.PowerCutoff

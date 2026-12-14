import IPRADerivations.Algebra.FiniteSeries.TwistPeriod
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerPower

/-! # Construct an exponent for a twist of length p^e − 1

Lift a nonzero residue to precision k(d+1) and take the reduced
representative. This precision works for any number of variables. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ModularArithmetic (teichmullerPower subst_teichmullerPower teichmuller_reduced_period)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def twistExponent (p k d g : PTm n) :=
  rem (teichmullerPower p (k * succ d) g) (pw (pw p k) (succ d))
omit [Coefficients] in
ipra_subst twistExponent [rem,subst_teichmullerPower,pw]

omit [Coefficients] in
theorem twist_exponent_period (p k d e g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hg : Γ ⊢[PRAAx] neg (dvd p g)) :
    Γ ⊢[PRAAx] rem (pw (twistExponent p k d g) (pred (pw p e))) (pw (pw p k) (succ d)) ≐ one := by
  unfold twistExponent
  ipra_rw [pw_pow] using [rem,pw]
  exact teichmuller_reduced_period _ _ _ _ hp (Common.one_le_mul _ _ hk (Common.one_le_succ d)) hg

variable [ModularCoefficients]

theorem twist_orbit_lift (p k F R S d L z g A e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (fixed : Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) A (jetUnit (pw p k) F R S (wordLength d L)) ≐ A)
    (init : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit (pw p k) F R S)
    (hz : Γ ⊢[PRAAx] coeffPower (pw p k) F R S z (pred (pw p e)) ≐ coeffUnit (pw p k) F R S)
    (hg : Γ ⊢[PRAAx] neg (dvd p g)) :
    Γ ⊢[PRAAx] twistOrbit (pw p k) F R S d L z (twistExponent p k d g) A (pred (pw p e)) ≐ A :=
  twist_orbit_period _ _ _ _ _ _ _ _ _ _ _ (le_trans hp.andE₁ (le_base_pw hk)) hF hR supp fixed init
    (Foundations.DyadicGain.amplitude_absorb (succ d)) hz (twist_exponent_period _ _ _ _ _ hp hk hg)

#print axioms twist_exponent_period
#print axioms twist_orbit_lift

end LeanProofs.IPRA.Algebra.FiniteSeries

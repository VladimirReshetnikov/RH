import IPRADerivations.Algebra.FiniteSeries.TwistFixedRoot
import IPRADerivations.Algebra.FiniteSeries.TwistCycle

/-! # A normalized coprime root of a cyclic norm is twist invariant -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (recoveryExponent subst_recoveryExponent recovery_exponent prime_not_dvd_pred_power)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients]

theorem twist_norm_root (p k F R S d L z s A Y m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hm : Γ ⊢[PRAAx] neg (dvd p m))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (fixed : Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) A (jetUnit (pw p k) F R S (wordLength d L)) ≐ A)
    (init : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit (pw p k) F R S)
    (hY : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Y)
    (cycle : Γ ⊢[PRAAx] twistOrbit (pw p k) F R S d L z s Y m ≐ Y)
    (norm : Γ ⊢[PRAAx] twistNorm (pw p k) F R S d L z s Y m ≐ jetPower (pw p k) F R S (wordLength d L) A m) :
    Γ ⊢[PRAAx] wordTwist (pw p k) F R S d L z s A ≐ A := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  refine twist_fixed_of_power p k F R S d L z s A m hp hk hF hR hm supp fixed init ?_
  exact (word_twist_congr _ _ _ _ _ _ _ _ norm.eqSymm).eqTrans
    ((twist_norm_cycle _ _ _ _ _ _ _ _ _ _ hq hF hR hY cycle).eqTrans norm)

#print axioms twist_norm_root

end LeanProofs.IPRA.Algebra.FiniteSeries

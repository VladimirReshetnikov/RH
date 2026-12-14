import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse
import IPRADerivations.DiophantineNumberTheory.ModularCertificate

/-! # Inverting a difference from one at prime-power precision

If a is different from 1 modulo p, a single inverse computation gives
a solution of D = 1 + aD modulo p^k. The representative 1 + (p^k−1)a
uses natural arithmetic throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul rem_add_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem one_minus_inverse (p k a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (ha : Γ ⊢[PRAAx] neg (rem a p ≐ one)) :
    let q := pw p k
    let D := primePowerInverse p k (one + pred q * a)
    Γ ⊢[PRAAx] rem D q ≐ rem (one + a * D) q := by
  let q := pw p k
  let b := one + pred q * a
  let D := primePowerInverse p k b
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have pos := Euler.N_pos hq
  have hqmul : Γ ⊢[PRAAx] q ≐ pw p (pred k) * p :=
    (congrAp2 powF (Common.pos_of_one_le hk) (.eqRefl _)).eqTrans (pw_succ _ _)
  have sum : Γ ⊢[PRAAx] b + a ≐ p * (pw p (pred k) * a) + one := by
    unfold b
    ipra_lc Groth.ι (Q.mk _ a) * (natEq hqmul - natEq pos)
  have hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero) := by
    refine .impI (ha.wk.impE ?_)
    have e : ((rem b p ≐ zero) :: Γ) ⊢[PRAAx] rem b p ≐ rem zero p :=
      Prf.hyp0.eqTrans (rem_zero _).eqSymm
    exact (congrAp2 remF (zero_add a).eqSymm (.eqRefl _)).eqTrans
      ((rem_add_congr (Euler.N_pos hp.andE₁.wk) e.eqSymm (.eqRefl _)).eqTrans
        ((congrAp2 remF sum.wk (.eqRefl _)).eqTrans
          ((rem_add_mul (Euler.N_pos hp.andE₁.wk) _ _).eqTrans
            (Euler.rem_small hp.andE₁.wk hp.andE₁.wk))))
  have inv := prime_power_inverse p k b hp hk hb
  have prod : Γ ⊢[PRAAx] D * b + a * D ≐ q * (a * D) + D := by
    unfold b
    ipra_lc -(Groth.ι (Q.mk _ a) * Groth.ι (Q.mk _ D)) * natEq pos
  exact (rem_add_mul pos (a * D) D).eqSymm.eqTrans
    ((congrAp2 remF prod.eqSymm (.eqRefl _)).eqTrans
      (rem_add_congr pos (inv.eqTrans (Euler.rem_small hq hq).eqSymm) (.eqRefl _)))

#print axioms one_minus_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

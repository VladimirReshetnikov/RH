import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerExponent
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiCarry

/-! # First residue of a lifted Jacobi moment

Retaining one positive power before removing multiples of q−1 makes
the exponent reduction valid at zero as well as at units. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Combinatorics.BinomialMoments (moment weights weights_at subst_data)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_sum_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem first_residue (k x : PTm n) {q j C B t : PTm n}
    (hq : Γ ⊢[PRAAx] prime q) (hb : Γ ⊢[PRAAx] le one B)
    (split : Γ ⊢[PRAAx] j*C ≐ B + t*pred q) :
    Γ ⊢[PRAAx] rem (pw x (j * liftExponent q k C)) q ≐ rem (pw x B) q := by
  have pos := Common.pos_of_one_le hb
  have e : Γ ⊢[PRAAx] j*C ≐ pred B + succ (t*pred q) := by
    ipra_lc natEq split + natEq pos
  refine (rem_of_eq (congrAp2 powF (lift_mul q k C j) (.eqRefl x))).eqTrans ?_
  refine (lift_residue k (j*C) x hq).eqTrans ?_
  refine (rem_of_eq ((congrAp2 powF e (.eqRefl x)).eqTrans (pw_add _ _ _))).eqTrans ?_
  refine (Division.rem_mul_congr_all (.eqRefl _) (RSA.fermat_pow hq x t)).eqTrans ?_
  exact rem_of_eq ((pw_succ x (pred B)).eqSymm.eqTrans (congrAp2 powF pos.eqSymm (.eqRefl x)))

theorem moment_residue (k : PTm n) {q h M A j : PTm n}
    (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (ua : Γ ⊢[PRAAx] gcd A M ≐ one)
    (hj : Γ ⊢[PRAAx] neg (dvd M j)) :
    Γ ⊢[PRAAx] rem (moment q (j*liftExponent q k (h*A)) (liftExponent q k (h*A)) (pred q)) q ≐
      jacobiResidue q (h*rem (A*j) M) (h*A) := by
  have live : Γ ⊢[PRAAx] neg (dvd M (A*j)) :=
    .impI (hj.wk.impE (Gcd.gauss (Gcd.coprime_symm ua.wk) .hyp0))
  have hb := Common.one_le_mul _ _ hh (OrderTactics.one_le_of_ne_zero live)
  have split : Γ ⊢[PRAAx] j*(h*A) ≐ h*rem (A*j) M + quo (A*j) M * pred q := by
    ipra_lc 𝔞 h * natEq (div_mod_eq (Γ := Γ) (A*j) M) - 𝔞 (quo (A*j) M) * natEq level
  unfold jacobiResidue moment
  refine rem_sum_congr weights weights (prime_eq_succ_pred hq) ?_
  ipra_enter [_hx] with [hq,hb,split] using [Fermat.subst_prime,subst_data,subst_liftExponent,rem,quo,subst_ap2]
  refine (rem_of_eq (weights_at _ _ _ _)).eqTrans (Prf.eqTrans ?_ (rem_of_eq (weights_at _ _ _ _).eqSymm))
  exact Division.rem_mul_congr_all (first_residue _ _ hq hb split) (lift_residue _ _ _ hq)

#print axioms moment_residue

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

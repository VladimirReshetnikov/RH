import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiMomentLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiProductCongruence
import IPRADerivations.Core.CongruenceTactic

/-! # First residue at a translated Jacobi character

At place u the translate v has exponent (hu)v. The prime row uses
the representative A = [vu] modulo M. Reducing the second exponent
to hA preserves a positive power, including at a zero base. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Combinatorics
open BinomialMoments (moment weights weights_at)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_sum_congr rem_mul_right_congr)
open private first_residue from
  IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiMomentLift

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M j u v C D t : PTm n}

private theorem power_period (x : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hc : Γ ⊢[PRAAx] le one C) (split : Γ ⊢[PRAAx] D ≐ C + t*pred q) :
    Γ ⊢[PRAAx] rem (pw x D) q ≐ rem (pw x C) q := by
  refine (lift_residue one D x hq).eqSymm.eqTrans ?_
  refine (rem_of_eq (congrAp2 powF (one_mul _).eqSymm (.eqRefl x))).eqTrans ?_
  exact first_residue one x hq hc ((one_mul D).eqTrans split)

theorem second_period (B : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hc : Γ ⊢[PRAAx] le one C) (split : Γ ⊢[PRAAx] D ≐ C + t*pred q) :
    Γ ⊢[PRAAx] jacobiResidue q B D ≐ jacobiResidue q B C := by
  unfold jacobiResidue moment
  refine rem_sum_congr weights weights (prime_eq_succ_pred hq) ?_
  ipra_enter [_hx] with [hq,hc,split] using [Fermat.subst_prime,BinomialMoments.subst_data]
  refine (rem_of_eq (weights_at _ _ _ _)).eqTrans (Prf.eqTrans ?_ (rem_of_eq (weights_at _ _ _ _).eqSymm))
  exact Division.rem_mul_congr_all (.eqRefl _) (power_period _ hq hc split)

def translatedResidue (q h M j v u : PTm n) :=
  jacobiResidue q (h*rem (rem (v*u) M*j) M) (h*rem (v*u) M)
ipra_subst translatedResidue [subst_jacobiResidue,rem,subst_ap2]

theorem translated_residue_lt (h M j v u : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] lt (translatedResidue q h M j v u) q :=
  Euler.rem_lt hq.andE₁ _

theorem translated_residue (k : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le two M) (uu : Γ ⊢[PRAAx] gcd u M ≐ one)
    (uv : Γ ⊢[PRAAx] gcd v M ≐ one) (hj : Γ ⊢[PRAAx] neg (dvd M j)) :
    Γ ⊢[PRAAx] rem (value q k j ((h*u)*v)) q ≐ translatedResidue q h M j v u := by
  have unit := Euler.cop_mul hm uv uu
  have hc := Common.one_le_mul _ _ hh
    (Common.one_le_of_pos (Euler.pos_of_cop hm (Euler.cop_rem hm unit)))
  have split : Γ ⊢[PRAAx] h*(v*u) ≐ h*rem (v*u) M + quo (v*u) M * pred q := by
    ipra_lc 𝔞 h * natEq (div_mod_eq (Γ := Γ) (v*u) M) - 𝔞 (quo (v*u) M) * natEq level
  have swap : Γ ⊢[PRAAx] (h*u)*v ≐ h*(v*u) := by ipra_ring
  ipra_rw [swap] using [rem,subst_value]
  refine (moment_residue k hq hh level unit hj).eqTrans ?_
  refine (second_period _ hq hc split).eqTrans ?_
  have left := rem_mul_right_congr j (Euler.N_pos hm) (Euler.rem_rem hm (v*u))
  unfold translatedResidue
  ipra_congr_app jacobiResidue [.eqRefl q,congrMul (.eqRefl h) left.eqSymm,.eqRefl (h*rem (v*u) M)]
    using [subst_jacobiResidue]

theorem translated_zero_iff (q h M j v u : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (translatedResidue q h M j v u ≐ zero)
      (jacobiBit q h M (rem (v*u) M) j ≐ one) :=
  .iffI (.impI (eqb_of_eq .hyp0)) (.impI (Common.eq_of_eqb .hyp0))

theorem translated_bit (k : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le two M) (uu : Γ ⊢[PRAAx] gcd u M ≐ one)
    (uv : Γ ⊢[PRAAx] gcd v M ≐ one) (hj : Γ ⊢[PRAAx] neg (dvd M j)) :
    Γ ⊢[PRAAx] eqb (rem (value q k j ((h*u)*v)) q) zero ≐ jacobiBit q h M (rem (v*u) M) j :=
  Common.congrEqb (translated_residue k hq hh level hm uu uv hj) (.eqRefl zero)

#print axioms second_period
#print axioms subst_translatedResidue
#print axioms translated_residue_lt
#print axioms translated_residue
#print axioms translated_zero_iff
#print axioms translated_bit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

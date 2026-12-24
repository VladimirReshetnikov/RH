import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiProduct

/-! # Translating the target of a power count

Multiplying the target by a unit's j-th power corresponds to multiplying
each source by that unit. This includes the zero target and exponent zero. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_right)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_pow_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q g t : PTm n}

private theorem scaled_hit (x : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (ug : Γ ⊢[PRAAx] gcd g q ≐ one) (small : Γ ⊢[PRAAx] lt t q) :
    Γ ⊢[PRAAx] eqb (rem (g*t) q) (rem (g*x) q) ≐ eqb t (rem x q) := by
  have st := Euler.rem_small hq small
  ipra_cases (eq_or_ne t (rem x q)) as [yes,no] with [ug,st]
  · exact (eqb_of_eq (Division.rem_mul_congr_all (.eqRefl (rem g q)) (st.eqTrans yes))).eqTrans
      (eqb_of_eq yes).eqSymm
  · refine Prf.eqTrans (eqb_of_ne (.impI ?_)) (eqb_of_ne no).eqSymm
    exact no.wk.impE (st.wk.eqSymm.eqTrans (Gcd.rem_mul_cancel_of_coprime ug.wk .hyp0))

private theorem power_hit_at (j a : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (ug : Γ ⊢[PRAAx] gcd g q ≐ one) (small : Γ ⊢[PRAAx] lt t q) :
    Γ ⊢[PRAAx] eqb (rem (pw g j * t) q) (rem (pw (rem (g*a) q) j) q) ≐
      eqb t (rem (pw a j) q) := by
  have pos := prime_eq_succ_pred hq
  have red := (rem_pow_congr pos (Division.rem_idempotent (x := g*a) pos) j).eqTrans
    (rem_of_eq (pw_mul_bases g a j))
  have unit := Gcd.coprime_symm (coprime_pow_right (Gcd.coprime_symm ug) j)
  exact (Common.congrEqb (.eqRefl _) red).eqTrans (scaled_hit _ hq.andE₁ unit small)

theorem power_hits (j : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (ug : Γ ⊢[PRAAx] gcd g q ≐ one) (small : Γ ⊢[PRAAx] lt t q) :
    Γ ⊢[PRAAx] powerTotal hit q j (rem (pw g j * t) q) ≐ powerTotal hit q j t := by
  unfold powerTotal
  refine NaturalAffinePermutation.sum_eq_of_affine _ _ q zero g _ _
    (le_trans Common.one_le_two hq.andE₁) ug ?_
  ipra_enter [_ha] with [hq,ug,small] using
    [Fermat.subst_prime,↓Gcd.subst_gcd,subst_data,rem,pw,subst_ap2]
  refine (congrInst2 _ (rem_of_eq (zero_add _)) (.eqRefl _)).eqTrans ?_
  refine (powers_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (powers_at _ _ _ _ _).eqSymm)
  rw [hit_at,hit_at]
  exact power_hit_at _ _ hq ug small

#print axioms power_hits

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

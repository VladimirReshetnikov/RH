import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Fixed points of multiplication modulo a prime power

If a is not congruent to one modulo q, the factor a−1 is coprime
to every power of q. Hence a fixed residue must be zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_left)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fixed_multiple {q k a S : PTm n} (hq : Γ ⊢[PRAAx] prime q)
    (ha : Γ ⊢[PRAAx] le one a) (ne : Γ ⊢[PRAAx] neg (rem a q ≐ rem one q))
    (fix : Γ ⊢[PRAAx] rem (a*S) (pw q k) ≐ rem S (pw q k)) :
    Γ ⊢[PRAAx] dvd (pw q k) S := by
  have eq := eq_add_of_le ha
  have live : Γ ⊢[PRAAx] neg (dvd q (monus a one)) :=
    .impI (ne.wk.impE ((rem_of_eq eq.wk).eqTrans (rem_add_of_dvd one .hyp0)))
  have split : Γ ⊢[PRAAx] monus a one * S + S ≐ a*S := by
    ipra_lc -𝔞 S * natEq eq
  have pos := Common.pos_pw (prime_eq_succ_pred hq) k
  exact Gcd.gauss (coprime_pow_left (gcd_prime hq live) k)
    ((rem_of_balanced_add pos split (zero_add S) (.eqRefl _) fix).eqTrans (rem_zero _))

#print axioms fixed_multiple

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.BinomialMomentResidues
import IPRADerivations.Combinatorics.BinomialNonvanishing

/-! # A prime-field vanishing test for a Jacobi sum

The natural lift 1 + (q−1)a represents 1−a modulo q. For
1 ≤ B ≤ q−1 and 0 ≤ C < q−1, the moment of a^B (1−a)^C
vanishes precisely when B+C < q−1. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialMoments (moment subst_moment)
open LeanProofs.IPRA.Combinatorics.Binomial (not_dvd_scaled_binom)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q B C : PTm n}

def jacobiResidue (q B C : PTm n) := rem (moment q B C (pred q)) q
ipra_subst jacobiResidue [subst_moment,rem,subst_ap2]

theorem complement_lift (a : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] rem (succ (pred q * a) + a) q ≐ rem one q := by
  refine (rem_of_eq ?_).eqTrans (rem_add_of_dvd one (dvd_mul_all a (dvd_refl q)))
  ipra_lc -𝔞 a * natEq (prime_eq_succ_pred hq)

theorem jacobi_zero (hq : Γ ⊢[PRAAx] prime q) (hb : Γ ⊢[PRAAx] le one B)
    (low : Γ ⊢[PRAAx] lt (B+C) (pred q)) :
    Γ ⊢[PRAAx] jacobiResidue q B C ≐ zero :=
  moment_below _ hq hb low

theorem jacobi_nonzero (hq : Γ ⊢[PRAAx] prime q)
    (hb : Γ ⊢[PRAAx] le one B) (ub : Γ ⊢[PRAAx] le B (pred q))
    (hc : Γ ⊢[PRAAx] lt C (pred q)) (high : Γ ⊢[PRAAx] le (pred q) (B+C)) :
    Γ ⊢[PRAAx] neg (jacobiResidue q B C ≐ zero) := by
  have small := Common.pred_lt (prime_eq_succ_pred hq)
  have unit := Common.not_dvd_of_lt (Common.one_le_pred hq.andE₁) small
  have live := not_dvd_scaled_binom hq (lt_of_le_of_lt (le_of_lt hc) small)
    (LeanProofs.IPRA.Order.monus_le_of_le_add high) unit
  have value := moment_above (pred q) hq hb ub hc high
  exact .impI (live.wk.impE (value.wk.eqSymm.eqTrans .hyp0))

#print axioms subst_jacobiResidue
#print axioms complement_lift
#print axioms jacobi_zero
#print axioms jacobi_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

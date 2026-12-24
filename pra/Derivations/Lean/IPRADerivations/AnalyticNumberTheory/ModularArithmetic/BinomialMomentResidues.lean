import IPRADerivations.Combinatorics.BinomialMoments
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerSums
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.FermatPowerSum
import IPRADerivations.Foundations.SingleResidueSum
import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedSum

/-! # Binomial moments with a single possible contributing exponent

Suppose 1 ≤ B ≤ q−1 and C < q−1. Among the exponents B+j with
0 ≤ j ≤ C only q−1 can contribute modulo q. For any natural slope d
the sum is zero below the threshold and has one explicit term above it. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialMoments (moment table data subst_data expand column)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Foundations.SingleIndexSums (rem_sum_supported_at)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_natural_sum)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q B C j : PTm n}

private theorem off_column (d : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hb : Γ ⊢[PRAAx] le one B) (bound : Γ ⊢[PRAAx] lt (B+j) (two * pred q))
    (miss : Γ ⊢[PRAAx] neg (B+j ≐ pred q)) :
    Γ ⊢[PRAAx] dvd q (inst2 (pB table) j (pairT q (data B C d))) := by
  have vanish := power_sum_off hq (le_trans hb (le_add_right _ _)) bound miss
  exact dvd_congr ((column _ _ _ _ _).eqTrans (mul_comm _ _)).eqSymm (dvd_mul_all _ vanish)

theorem moment_below (d : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hb : Γ ⊢[PRAAx] le one B) (low : Γ ⊢[PRAAx] lt (B+C) (pred q)) :
    Γ ⊢[PRAAx] dvd q (moment q B C d) := by
  refine dvd_congr (expand _ _ _ _).eqSymm
    (dvd_natural_sum _ _ _ _ (le_trans Common.one_le_two hq.andE₁) ?_)
  ipra_enter [hj] with [hq,hb,low] using [Fermat.subst_prime,subst_data,subst_pairT]
  have small := lt_of_le_of_lt (add_le_add_left _ (Common.le_of_lt_succ hj)) low
  refine off_column _ hq hb ?_ (Common.ne_of_lt small)
  exact le_trans small (le_congr (one_mul _) (.eqRefl _)
    (Common.mul_le_mul Common.one_le_two (le_refl _)))

theorem moment_above (d : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hb : Γ ⊢[PRAAx] le one B) (ub : Γ ⊢[PRAAx] le B (pred q))
    (hc : Γ ⊢[PRAAx] lt C (pred q)) (high : Γ ⊢[PRAAx] le (pred q) (B+C)) :
    Γ ⊢[PRAAx] rem (moment q B C d) q ≐
      rem (pw d (monus (pred q) B) * pred q * binom C (monus (pred q) B)) q := by
  have inside := Common.lt_succ_of_le (LeanProofs.IPRA.Order.monus_le_of_le_add high)
  refine (rem_of_eq (expand _ _ _ _)).eqTrans ((rem_sum_supported_at (pB table)
    (prime_eq_succ_pred hq) inside ?_).eqTrans ?_)
  · ipra_enter [hj,off] with [hq,hb,ub,hc] using [Fermat.subst_prime,subst_data,subst_pairT]
    refine off_column _ hq hb ?_ (.impI (off.wk.impE ?_))
    · ipra_le sl ub + sl hc + sl (Common.le_of_lt_succ hj)
    · exact (congrMonus Prf.hyp0.eqSymm (.eqRefl _)).eqTrans (add_monus' _ _)
  · refine (rem_of_eq (column _ _ _ _ _)).eqTrans ?_
    have power := (rem_of_eq (congrAp2 _ (.eqRefl q) (eq_add_of_le ub).eqSymm)).eqTrans
      (fermat_power_sum hq)
    exact (Division.rem_mul_congr_all (.eqRefl _) power).eqTrans (rem_of_eq (by ipra_ring))

#print axioms moment_below
#print axioms moment_above

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

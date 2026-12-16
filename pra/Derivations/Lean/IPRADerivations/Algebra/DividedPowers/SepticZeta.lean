import IPRADerivations.Algebra.FiniteSeries.SepticFrobenius
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveFrobenius
import IPRADerivations.Core.ParityArith
import IPRADerivations.Foundations.NumeralPrimes
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue

/-! # The square of `63^((p−1)/4)` is `−1`

For a prime `p = 4j + 1` at which `x² + 7` has no root, `ζ = 63^j` satisfies
`ζ² ≡ −1 (mod p)`. Indeed `63 ≡ (−7)·(−9)`, Euler's criterion gives
`(−7)^(2j) ≡ −1` (`euler_opposite`), and `(−9)^(2j) = ((−1)²)^j·3^(4j) ≡ 1`
by Fermat. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd)
open LeanProofs.IPRA.Algebra.FiniteSeries (euler_opposite)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `pred (x + 1) = x`. -/
theorem pred_add_one (x : PTm n) : Γ ⊢[PRAAx] pred (x + one) ≐ x :=
  (congrPred ((add_succ x zero).eqTrans (congrSucc (add_zero x)))).eqTrans (pred_succ x)

/-- `a^(j+j) = (a·a)^j`. -/
theorem pw_double (a j : PTm n) : Γ ⊢[PRAAx] pw a (j + j) ≐ pw (a * a) j :=
  (pw_add a j j).eqTrans (pw_mul_bases a a j).eqSymm

/-- `(p − 1)² ≡ 1 (mod p)`. -/
theorem pred_square_rem (p : PTm n) (h2 : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rem (pred p * pred p) p ≐ one := by
  have pos := le_trans Common.one_le_two h2
  have hM := Common.pos_of_one_le pos
  have hp2 : Γ ⊢[PRAAx] p ≐ succ (succ (monus p two)) :=
    (eq_add_of_le h2).eqTrans (by ipra_ring)
  have e : Γ ⊢[PRAAx] pred p * pred p ≐ p * monus p two + one := by
    have pp : Γ ⊢[PRAAx] pred p ≐ succ (monus p two) := (congrPred hp2).eqTrans (pred_succ _)
    refine (congrMul pp pp).eqTrans ?_
    refine Prf.eqTrans ?_ (congrAdd (congrMul hp2.eqSymm (.eqRefl _)) (.eqRefl _))
    apply deriveNat; ipra_simps; ring
  exact (congrAp2 remF e (.eqRefl _)).eqTrans
    (div_mod_unique_at (x := p * monus p two + one) (q := monus p two) (r := one) hM (.eqRefl _) h2).andE₂

/-- `ζ² ≡ −1` for `ζ = 63^j` and `p = 4j + 1`. -/
theorem septic_zeta_square (p j : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (miss : Γ ⊢[PRAAx] noRoot p (num 7)) (big : Γ ⊢[PRAAx] lt (num 3) p)
    (split : Γ ⊢[PRAAx] p ≐ num 4 * j + one) :
    Γ ⊢[PRAAx] rem (pw (num 63) j * pw (num 63) j) p ≐ pred p := by
  have h2 := hp.andE₁
  have hM := prime_eq_succ_pred hp
  -- the exponent `(p−1)/2 = 2j`
  have half2 : Γ ⊢[PRAAx] half p ≐ j + j := by
    have two_half : Γ ⊢[PRAAx] two * half p + one ≐ two * (j + j) + one :=
      (odd_of hodd).eqSymm.eqTrans (split.eqTrans (by ipra_ring))
    have h := (pred_add_one _).eqSymm.eqTrans ((congrPred two_half).eqTrans (pred_add_one _))
    exact mul_eq_cancel_at (c := one) (.eqRefl _) h
  have zz : Γ ⊢[PRAAx] pw (num 63) j * pw (num 63) j ≐ pw (num 63) (half p) :=
    (pw_add _ _ _).eqSymm.eqTrans (congrAp2 powF half2.eqSymm (.eqRefl _))
  -- `63 ≡ ((p−1)·7)·((p−1)·9)`
  have sq1 := pred_square_rem p h2
  have e63 : Γ ⊢[PRAAx] (pred p * num 7) * (pred p * num 9) ≐ (pred p * pred p) * num 63 := by
    apply deriveNat; ipra_simps; ring
  have r63 : Γ ⊢[PRAAx] rem ((pred p * num 7) * (pred p * num 9)) p ≐ rem (num 63) p :=
    (congrAp2 remF e63 (.eqRefl _)).eqTrans
      ((rem_mul_congr2 hM (sq1.eqTrans (Euler.rem_small h2 h2).eqSymm) (.eqRefl _)).eqTrans
        (congrAp2 remF (one_mul _) (.eqRefl _)))
  -- `((p−1)·9)^(2j) ≡ 1`
  have three : Γ ⊢[PRAAx] neg (dvd p (num 3)) :=
    ModularArithmetic.not_dvd_of_lt (num_le (a := 1) (b := 3) (by decide)) big
  have f3 := RSA.fermat_unit_at hp three
  have p4 : Γ ⊢[PRAAx] (j + j) + (j + j) ≐ pred p :=
    (by ipra_ring : Γ ⊢[PRAAx] (j + j) + (j + j) ≐ num 4 * j).eqTrans ((pred_add_one _).eqSymm.eqTrans (congrPred split.eqSymm))
  have nine : Γ ⊢[PRAAx] rem (pw (pred p * num 9) (j + j)) p ≐ one := by
    have e9 : Γ ⊢[PRAAx] num 9 ≐ num 3 * num 3 := by ipra_ring
    have a : Γ ⊢[PRAAx] pw (pred p * num 9) (j + j) ≐ pw (pred p * pred p) j * pw (num 3) (pred p) :=
      (pw_mul_bases _ _ _).eqTrans (congrMul (pw_double _ _)
        ((congrAp2 powF (.eqRefl _) e9).eqTrans ((pw_mul_bases _ _ _).eqTrans
          ((pw_add _ _ _).eqSymm.eqTrans (congrAp2 powF p4 (.eqRefl _))))))
    refine (congrAp2 remF a (.eqRefl _)).eqTrans ?_
    refine (rem_mul_congr2 hM (Order.pw_rem_congr hM (sq1.eqTrans (Euler.rem_small h2 h2).eqSymm) j)
      f3).eqTrans ?_
    exact (congrAp2 remF ((congrMul (pw_base_one j) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _)).eqTrans
      (Euler.rem_small h2 h2)
  have euler := euler_opposite p (num 7) hp hodd miss
  have predlt : Γ ⊢[PRAAx] lt (pred p) p := Common.pred_lt hM
  have nineH : Γ ⊢[PRAAx] rem (pw (pred p * num 9) (half p)) p ≐ one :=
    (congrAp2 remF (congrAp2 powF half2 (.eqRefl _)) (.eqRefl _)).eqTrans nine
  have r63h := Order.pw_rem_congr hM r63 (half p)
  have prod : Γ ⊢[PRAAx] rem (pw ((pred p * num 7) * (pred p * num 9)) (half p)) p ≐ pred p :=
    (congrAp2 remF (pw_mul_bases _ _ _) (.eqRefl _)).eqTrans
      ((rem_mul_congr2 hM (euler.eqTrans (Euler.rem_small h2 predlt).eqSymm)
        (nineH.eqTrans (Euler.rem_small h2 h2).eqSymm)).eqTrans
        ((congrAp2 remF ((mul_comm _ _).eqTrans (one_mul _)) (.eqRefl _)).eqTrans (Euler.rem_small h2 predlt)))
  exact (congrAp2 remF zz (.eqRefl _)).eqTrans (r63h.eqSymm.eqTrans prod)

#print axioms pred_square_rem
#print axioms septic_zeta_square

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared

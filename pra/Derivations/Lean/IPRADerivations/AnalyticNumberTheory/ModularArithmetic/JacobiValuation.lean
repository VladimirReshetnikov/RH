import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiMomentLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiProductCongruence
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.SingleFactorValuation

/-! # Exact valuation of the lifted Jacobi sum

At every precision k ≥ 2 the natural lift is positive and its valuation
is the no-carry bit. Only j must be nonzero modulo the level. When j+1
is a multiple of the level the sum is already a unit by the residue test. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open Valuation (val single_factor no_square_of_product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k h M A j : PTm n}

theorem value_bit (k : PTm n) (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (hm : Γ ⊢[PRAAx] le two M)
    (ha : Γ ⊢[PRAAx] lt A M) (ua : Γ ⊢[PRAAx] gcd A M ≐ one)
    (hj : Γ ⊢[PRAAx] neg (dvd M j)) :
    Γ ⊢[PRAAx] eqb (rem (value q k j (h*A)) q) zero ≐ lowBit M A j :=
  (Common.congrEqb (moment_residue k hq hh level ua hj) (.eqRefl zero)).eqTrans
    (jacobi_bit hq hh level hm ha ua hj)

theorem valuation (hq : Γ ⊢[PRAAx] prime q) (hk : Γ ⊢[PRAAx] le two k)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le two M) (ha : Γ ⊢[PRAAx] lt A M)
    (ua : Γ ⊢[PRAAx] gcd A M ≐ one) (hj : Γ ⊢[PRAAx] neg (dvd M j)) :
    Γ ⊢[PRAAx] (value q k j (h*A) ≐ succ (pred (value q k j (h*A)))) ⋏
      (val q (value q k j (h*A)) ≐ lowBit M A j) := by
  have bit := value_bit k hq hh level hm ha ua hj
  suffices bound : Γ ⊢[PRAAx] neg (dvd (pw q two) (value q k j (h*A))) by
    have v := single_factor hq.andE₁ bound
    exact .andI v.andE₁ (v.andE₂.eqTrans bit)
  have pos := Common.one_le_of_pos (Euler.pos_of_cop hm ua)
  ipra_cases (lt_or_le (rem (A*j) M + A) M) as [low,high] with [hq,hk,hh,level,hm,ha,ua,hj,bit,pos]
  · exact no_square_of_product hq.andE₁ hk (product_at_level hq (le_trans Common.one_le_two hk)
      hh level hm ua hj (successor_off ha pos low))
  · have zeroBit := bit.eqTrans (low_bit_of_le ha high)
    refine .impI (succ_ne_zero ((eqb_of_eq ?_).eqSymm.eqTrans zeroBit.wk))
    exact dvd_trans_all (Common.dvd_pw q Common.one_le_two) .hyp0

#print axioms value_bit
#print axioms valuation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

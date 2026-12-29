import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.FactorialPrimeRange

/-! # Recover an integer from valuations below a bound on its prime divisors

The residual cofactor in the factor vector invariant is one. Otherwise
its least prime divisor would contradict the support hypothesis. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.FactorVector

open_ipra
open FactorialSupport (below below_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m c : PTm n}

private theorem cof_one_of_below (h : Γ ⊢[PRAAx] below m N)
    (cp : Γ ⊢[PRAAx] c ≐ succ (pred c)) (d : Γ ⊢[PRAAx] dvd c m)
    (hg : Γ ⊢[PRAAx] good N c) : Γ ⊢[PRAAx] c ≐ one := by
  ipra_cases hg as [small,late] with [cp,d,h]
  · exact le_antisymm small (one_le_pos cp)
  ipra_cases lt_or_le c two as [small,big] with [cp,d,h,late]
  · exact le_antisymm (lt_two_le_one small) (one_le_pos cp)
  have miss := below_at h (lpf_prime' big) late
  exact .botE _ (miss.impE (dvd_trans_all (lpf_dvd' big) d))

theorem reconstruct_of_below (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] below m N) :
    Γ ⊢[PRAAx] R N m ≐ m := by
  have pos := Common.pos_of_one_le hm
  have iv := inv_all (N := N) pos
  have me := factor_of_dvd iv.andE₁
  have d := dvd_of_multiple (me.eqTrans (mul_comm _ _))
  have c1 := cof_one_of_below h (pos_right pos me) d iv.andE₂
  exact ((congrMul (.eqRefl _) c1).eqTrans (Common.mul_one_right _)).eqSymm.eqTrans me.eqSymm

#print axioms reconstruct_of_below

end LeanProofs.IPRA.AnalyticNumberTheory.FactorVector

import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiCarry

/-! # Exponents away from multiples of the Jacobi level

For q−1 = hM and a unit A modulo M, a multiple j(hA) can be
divisible by q−1 only if M divides j. A step without a carry
also rules out divisibility of the next index. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exponent_off {q h M A j : PTm n} (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (ua : Γ ⊢[PRAAx] gcd A M ≐ one)
    (hj : Γ ⊢[PRAAx] neg (dvd M j)) :
    Γ ⊢[PRAAx] neg (dvd (pred q) (j*(h*A))) := by
  ipra_enter [hit] with [hh, level, ua, hj]
  have d := dvd_congr ((mul_comm j _).eqTrans (mul_assoc h A j)) (dvd_congr_left level hit)
  refine hj.impE (Gcd.gauss (Gcd.coprime_symm ua) ?_)
  exact dvd_of_multiple (Common.mul_cancel_eq (Common.pos_of_one_le hh)
    ((factor_of_dvd d).eqTrans (mul_assoc _ _ _)))

theorem exponent_unit {q h M A : PTm n} (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (hm : Γ ⊢[PRAAx] le two M)
    (ua : Γ ⊢[PRAAx] gcd A M ≐ one) :
    Γ ⊢[PRAAx] neg (dvd (pred q) (h*A)) :=
  .impI ((exponent_off hh.wk level.wk ua.wk (Common.not_dvd_one hm.wk)).impE
    (dvd_congr (one_mul _).eqSymm .hyp0))

theorem successor_off {M A j : PTm n}
    (ha : Γ ⊢[PRAAx] lt A M) (pos : Γ ⊢[PRAAx] le one A)
    (low : Γ ⊢[PRAAx] lt (rem (A*j) M + A) M) :
    Γ ⊢[PRAAx] neg (dvd M (succ j)) :=
  .impI (succ_ne_zero ((low_bit_of_lt low.wk).eqSymm.eqTrans
    (low_bit_of_dvd_succ ha.wk pos.wk .hyp0)))

#print axioms exponent_off
#print axioms exponent_unit
#print axioms successor_off

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

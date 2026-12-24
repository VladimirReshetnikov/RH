import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiMomentTest
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueLowBit

/-! # Carry criterion for a prime-field Jacobi residue

For q−1 = hM and A a reduced unit, use the exponents h[Aj] and hA.
The vanishing bit is the indicator of addition without a carry.
The index j is unrestricted except that it must be nonzero modulo M. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q M h A j : PTm n}

def jacobiBit (q h M A j : PTm n) :=
  eqb (jacobiResidue q (h * rem (A*j) M) (h*A)) zero
ipra_subst jacobiBit [subst_eqb,subst_jacobiResidue,rem,subst_ap2]

theorem jacobi_bit (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (hm : Γ ⊢[PRAAx] le two M)
    (ha : Γ ⊢[PRAAx] lt A M) (ua : Γ ⊢[PRAAx] gcd A M ≐ one)
    (hj : Γ ⊢[PRAAx] neg (dvd M j)) :
    Γ ⊢[PRAAx] jacobiBit q h M A j ≐ lowBit M A j := by
  have pos : Γ ⊢[PRAAx] neg (dvd M (A*j)) :=
    .impI (hj.wk.impE (Gcd.gauss (Gcd.coprime_symm ua.wk) .hyp0))
  have hb := Common.one_le_mul _ _ hh (OrderTactics.one_le_of_ne_zero pos)
  have ub := le_congr (.eqRefl _) level.eqSymm (mul_le_mul_left h (le_of_lt (Euler.rem_lt hm (A*j))))
  have hc := lt_congr (.eqRefl _) level.eqSymm (LeanProofs.IPRA.Order.mul_lt_mul_left hh ha)
  have split : Γ ⊢[PRAAx] h * (rem (A*j) M + A) ≐ h * rem (A*j) M + h*A := by ipra_ring
  ipra_cases (lt_or_le (rem (A*j) M + A) M) as [low,high] with [hq,hh,level,ha,hb,ub,hc,split]
  · have small := lt_congr split level.eqSymm (LeanProofs.IPRA.Order.mul_lt_mul_left hh low)
    exact (eqb_of_eq (jacobi_zero hq hb small)).eqTrans (low_bit_of_lt low).eqSymm
  · have large := le_congr level.eqSymm split (mul_le_mul_left h high)
    exact (eqb_of_ne (jacobi_nonzero hq hb ub hc large)).eqTrans (low_bit_of_le ha high).eqSymm

#print axioms subst_jacobiBit
#print axioms jacobi_bit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

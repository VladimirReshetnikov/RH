import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NaturalAffinePermutation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiMomentTest

/-! # An affine kernel for the Jacobi product

Modulo q the kernel is r^j (r + (1−r)s). For each r other than
zero and one this is an affine permutation in s. The companion
at 2 ≤ s < q uses the slope s/(s−1). -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q j r : PTm n}

def argument (q j a : PTm n) := pw a j * succ (pred q * a)
def kernel (q j r s : PTm n) := pw r j * (r + s + pred q * r * s)
def slope (q s : PTm n) := s * inverseResidue (pred s) q
def companion (q j s : PTm n) := s * pw (slope q s) j
ipra_subst argument [pw,subst_ap2]
ipra_subst kernel [pw,subst_ap2]
ipra_subst slope [subst_inverseResidue]
ipra_subst companion [pw,subst_ap2,subst_slope]

theorem affine (q j r s : PTm n) :
    Γ ⊢[PRAAx] kernel q j r s ≐ pw r j * r + argument q j r * s := by
  unfold kernel argument
  ipra_ring

theorem argument_unit (j : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hr : Γ ⊢[PRAAx] le two r) (small : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] gcd (argument q j r) q ≐ one := by
  have live := gcd_prime hq (Common.not_dvd_of_lt (le_trans Common.one_le_two hr) small)
  refine Euler.cop_mul hq.andE₁ (Gcd.coprime_symm (coprime_pow_right live j))
    (Gcd.coprime_symm (gcd_prime hq (.impI ?_)))
  refine (Common.ne_of_lt hr).wk.impE ?_
  have eq := (rem_of_eq (add_comm _ _)).eqTrans (complement_lift r hq)
  exact (Euler.rem_small hq.andE₁.wk hq.andE₁.wk).eqSymm.eqTrans
    (eq.wk.eqSymm.eqTrans ((rem_add_of_dvd r .hyp0).eqTrans (Euler.rem_small hq.andE₁.wk small.wk)))

theorem zero_row (q s : PTm n) (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] kernel q j zero s ≐ zero :=
  mul_eq_zero_of_left (Common.pw_zero_base (Common.pos_of_one_le hj))

theorem one_row (j s : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] rem (kernel q j one s) q ≐ one := by
  refine (rem_of_eq ?_).eqTrans ((rem_add_of_dvd one (dvd_mul_all s (dvd_refl q))).eqTrans
    (Euler.rem_small hq.andE₁ hq.andE₁))
  unfold kernel
  ipra_rw [pw_base_one,one_mul]
  ipra_lc -𝔞 s * natEq (prime_eq_succ_pred hq)

theorem zero_column (q j r : PTm n) :
    Γ ⊢[PRAAx] kernel q j r zero ≐ pw r (succ j) := by
  unfold kernel
  ipra_rw [pw_succ]
  ipra_ring

theorem one_column (j r : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] rem (kernel q j r one) q ≐ rem (pw r j) q := by
  refine (rem_of_eq ?_).eqTrans (rem_add_of_dvd (pw r j) (dvd_mul_all (pw r j*r) (dvd_refl q)))
  unfold kernel
  ipra_lc -𝔞 (pw r j)*𝔞 r * natEq (prime_eq_succ_pred hq)

#print axioms subst_argument
#print axioms subst_kernel
#print axioms subst_slope
#print axioms subst_companion
#print axioms affine
#print axioms argument_unit
#print axioms zero_row
#print axioms one_row
#print axioms zero_column
#print axioms one_column

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

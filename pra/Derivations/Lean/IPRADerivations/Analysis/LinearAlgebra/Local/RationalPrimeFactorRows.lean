import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLeftEigenCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeFactorSolution

/-! # Testing a factored scalar one row at a time

Suppose J C = pI and a row acts by scalars on both factors modulo p.
If the scalar of J is a unit, the row kills C. Otherwise the row
kills J and we ask that it kill B as well. In both cases it kills C B.
Only the scalar of J needs to be tested. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalLocalEigenvalueCount (integral_scalarOfNat)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_right)
open RationalLocalModuleLength (peDivRect subst_peDivRect peDivRect_congr_matEq
  peDivRect_matMul_left peDivRect_matMul_right peDivRect_scale_pPow peDivRect_zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel)
open RationalNaturalScaling (scale_zero)
open RationalPrimeValuationOrder (atLeast_zero_of_integral)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k L J C A B a c m r s : PTm n}

theorem divisibleAt (hp : Γ ⊢[PRAAx] prime p) (eq : Γ ⊢[PRAAx] modAt p k A B m r)
    (b : Γ ⊢[PRAAx] peDivRect p k B m r) :
    Γ ⊢[PRAAx] peDivRect p k A m r :=
  divide_integral hp (of_equal hp (matEq_symm (matAdd_sub_cancel A B m r))
    (sum_bound hp eq (bound_of_divisible hp b)))

theorem read_product (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] actsLeft p k A L m s a) (b : Γ ⊢[PRAAx] integralRect p B m r) :
    Γ ⊢[PRAAx] modAt p k (matMul L (matMul A B m m r) s m r)
      (scaleMat (natCode a) (matMul L B s m r) s r) s r :=
  transAt hp (eqAt hp (matEq_symm (matMul_assoc _ _ _ _ _ _ _)))
    (transAt hp (rightAt hp act b) (eqAt hp (scaleMat_mul_right _ _ _ _ _ _)))

theorem row_preserves_zero (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] actsLeft p k A L m s a) (b : Γ ⊢[PRAAx] integralRect p B m r)
    (z : Γ ⊢[PRAAx] peDivRect p k (matMul L B s m r) s r) :
    Γ ⊢[PRAAx] peDivRect p k (matMul L (matMul A B m m r) s m r) s r := by
  refine divisibleAt hp (read_product hp act b) (divide_integral hp ?_)
  refine change_bound ?_ (bound_scale hp (atLeast_zero_of_integral hp (integral_scalarOfNat p a hp))
    (bound_of_divisible hp z))
  unfold ZT.eq
  ipra_ring

theorem row_kills_factor (hp : Γ ⊢[PRAAx] prime p)
    (l : Γ ⊢[PRAAx] integralRect p L s m) (act : Γ ⊢[PRAAx] actsLeft p one J L m s a)
    (off : Γ ⊢[PRAAx] dvd p a) :
    Γ ⊢[PRAAx] peDivRect p one (matMul L J s m m) s m := by
  refine divisibleAt hp (actsLeft_rem hp l (b := zero) ?_ act) ?_
  · ipra_rw [Common.pw_one] using [rem]
    exact off.eqTrans (rem_zero p).eqSymm
  · exact peDivRect_congr_matEq hp (scale_zero _ _ _) (peDivRect_zeroMat _ _ _ _ hp)

theorem row_kills_complement (hp : Γ ⊢[PRAAx] prime p)
    (fac : Γ ⊢[PRAAx] matEq (matMul J C m m m) (scaleMat (natCode p) (identityMat m) m m) m m)
    (l : Γ ⊢[PRAAx] integralRect p L s m) (ic : Γ ⊢[PRAAx] integralRect p C m m)
    (act : Γ ⊢[PRAAx] actsLeft p one J L m s a)
    (on : Γ ⊢[PRAAx] neg (dvd p a)) :
    Γ ⊢[PRAAx] peDivRect p one (matMul L C s m m) s m := by
  have nz : Γ ⊢[PRAAx] neg (a ≐ zero) :=
    .impI (on.wk.impE ((rem_of_eq .hyp0).eqTrans (rem_zero p)))
  have unit := natural_unit hp (OrderTactics.one_le_of_ne_zero nz) on
  have z := peDivRect_scale_pPow (e := one) hp (integralRect_identityMat p m hp)
  ipra_rw [pPow_one] at z using [subst_peDivRect,subst_scaleMat]
  have kill := peDivRect_matMul_left hp l (peDivRect_congr_matEq hp fac z)
  exact divide_integral hp (unscale hp unit (bound_of_divisible hp
    (divisibleAt hp (symmAt hp (read_product hp act ic)) kill)))

theorem row_quotient (hp : Γ ⊢[PRAAx] prime p)
    (fac : Γ ⊢[PRAAx] matEq (matMul J C m m m) (scaleMat (natCode p) (identityMat m) m m) m m)
    (l : Γ ⊢[PRAAx] integralRect p L s m) (ic : Γ ⊢[PRAAx] integralRect p C m m)
    (ib : Γ ⊢[PRAAx] integralRect p B m r)
    (j : Γ ⊢[PRAAx] actsLeft p one J L m s a) (comp : Γ ⊢[PRAAx] actsLeft p one C L m s c)
    (target : Γ ⊢[PRAAx] dvd p a ⟶ peDivRect p one (matMul L B s m r) s r) :
    Γ ⊢[PRAAx] peDivRect p one (matMul L (matMul C B m m r) s m r) s r := by
  ipra_cases eq_or_ne (rem a p) zero as [off,on] with [hp,fac,l,ic,ib,j,comp,target]
  · exact row_preserves_zero hp comp ib (target.impE off)
  exact peDivRect_congr_matEq hp (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (peDivRect_matMul_right hp (row_kills_complement hp fac l ic j on) ib)

#print axioms divisibleAt
#print axioms read_product
#print axioms row_preserves_zero
#print axioms row_kills_factor
#print axioms row_kills_complement
#print axioms row_quotient

end LeanProofs.IPRA.Analysis.RationalMatrixValuation

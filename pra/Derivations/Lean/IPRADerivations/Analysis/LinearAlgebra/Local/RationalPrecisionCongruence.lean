import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSignedMatrixScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalValuationClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # Rectangular matrix congruences at an arbitrary prime power

Both sides may have denominators. Only the difference must have
valuation at least k. At k = 1 this is the relation sameMod. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode natCode_add natCode_multiply)
open RationalBlockTriangular (matAdd matAdd_assoc matAdd_congr_matEq)
open RationalDivision (rationalEq_of_eq)
open RationalLocalEigenvalueCount (integral_scalarOfNat)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_self matSub_congr_matEq
  matAdd_sub_cancel matAdd_exchange matMul_sub_left matMul_sub_right scaleMat_sub)
open RationalNaturalScaling (scalar_add)
open RationalPrimeValuationOrder (atLeast_zero_of_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k A B C D h m r : PTm n}

def modAt (p k A B m r : PTm n) := bound p (matSub A B m r) m r (ZT.ofNat k)
ipra_subst modAt [subst_bound,subst_matSub]

theorem eqAt (hp : Γ ⊢[PRAAx] prime p) (ab : Γ ⊢[PRAAx] matEq A B m r) :
    Γ ⊢[PRAAx] modAt p k A B m r :=
  of_equal hp (matEq_trans (matSub_congr_matEq ab (matEq_refl _ _ _)) (matSub_self _ _ _))
    (zero_bound _ _ _ _)

theorem symmAt (hp : Γ ⊢[PRAAx] prime p) (ab : Γ ⊢[PRAAx] modAt p k A B m r) :
    Γ ⊢[PRAAx] modAt p k B A m r :=
  reverse_difference hp ab

theorem transAt (hp : Γ ⊢[PRAAx] prime p) (ab : Γ ⊢[PRAAx] modAt p k A B m r)
    (bc : Γ ⊢[PRAAx] modAt p k B C m r) : Γ ⊢[PRAAx] modAt p k A C m r := by
  refine of_equal hp (sub_of_sum ?_) (sum_bound hp ab bc)
  exact matEq_trans (matAdd_assoc _ _ _ _ _) (matEq_trans
    (matAdd_congr_matEq (matEq_refl _ _ _) (matAdd_sub_cancel _ _ _ _)) (matAdd_sub_cancel _ _ _ _))

theorem addAt (hp : Γ ⊢[PRAAx] prime p)
    (ab : Γ ⊢[PRAAx] modAt p k A B m r) (cd : Γ ⊢[PRAAx] modAt p k C D m r) :
    Γ ⊢[PRAAx] modAt p k (matAdd A C m r) (matAdd B D m r) m r := by
  refine of_equal hp (sub_of_sum ?_) (sum_bound hp ab cd)
  exact matEq_trans (matAdd_exchange _ _ _ _ _ _)
    (matAdd_congr_matEq (matAdd_sub_cancel _ _ _ _) (matAdd_sub_cancel _ _ _ _))

theorem leftAt (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] integralRect p C h m)
    (ab : Γ ⊢[PRAAx] modAt p k A B m r) :
    Γ ⊢[PRAAx] modAt p k (matMul C A h m r) (matMul C B h m r) h r :=
  of_equal hp (matEq_symm (matMul_sub_right _ _ _ _ _ _)) (integral_left hp u ab)

theorem rightAt (hp : Γ ⊢[PRAAx] prime p) (ab : Γ ⊢[PRAAx] modAt p k A B m r)
    (u : Γ ⊢[PRAAx] integralRect p C r h) :
    Γ ⊢[PRAAx] modAt p k (matMul A C m r h) (matMul B C m r h) m h :=
  of_equal hp (matEq_symm (matMul_sub_left _ _ _ _ _ _)) (integral_right hp ab u)

theorem scaleAt (t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ab : Γ ⊢[PRAAx] modAt p k A B m r) :
    Γ ⊢[PRAAx] modAt p k (scaleMat (natCode t) A m r) (scaleMat (natCode t) B m r) m r := by
  refine of_equal hp (matEq_symm (scaleMat_sub _ _ _ _ _)) ?_
  refine change_bound ?_ (bound_scale hp (atLeast_zero_of_integral hp (integral_scalarOfNat p t hp)) ab)
  unfold ZT.eq
  ipra_ring

theorem nat_scale_add (a b X m r : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (scaleMat (natCode a) X m r) (scaleMat (natCode b) X m r) m r)
      (scaleMat (natCode (a+b)) X m r) m r :=
  matEq_trans (scalar_add _ _ _ _ _) (scaleMat_congr_matEq
    (rationalEq_of_eq (natCode_add _ _)) (matEq_refl _ _ _))

theorem nat_scale_mul (a b X m r : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode a) (scaleMat (natCode b) X m r) m r)
      (scaleMat (natCode (a*b)) X m r) m r :=
  matEq_trans (scaleMat_scaleMat _ _ _ _ _) (scaleMat_congr_matEq
    (rationalEq_of_eq (natCode_multiply _ _)) (matEq_refl _ _ _))

#print axioms subst_modAt
#print axioms eqAt
#print axioms symmAt
#print axioms transAt
#print axioms addAt
#print axioms leftAt
#print axioms rightAt
#print axioms scaleAt
#print axioms nat_scale_add
#print axioms nat_scale_mul

end LeanProofs.IPRA.Analysis.RationalMatrixValuation

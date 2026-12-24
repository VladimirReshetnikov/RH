import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # Integral interpolation between a matrix and the identity

The same difference I − L gives the quotient matrices at both endpoints.
At a divisor of a the blend agrees with L. At a prime where a has
remainder one it agrees with the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalScalarInterpolation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq)
open RationalBorderScale (border subst_border)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_of_eq)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integer_add integer_border integer_neg)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra (matEq matEq_refl matEq_symm matEq_trans)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalNaturalScaling (scale_succ)
open RationalScaledKernel (scale_product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L m a s p : PTm n}

def difference (L m : PTm n) := matSub (border one m) L m m
def blend (L m a : PTm n) := matAdd L (scaleMat (natCode a) (difference L m) m m) m m

ipra_subst difference [subst_matSub,subst_border]
ipra_subst blend [subst_matAdd,subst_scaleMat,subst_natCode,subst_difference]

theorem integer_difference (il : Γ ⊢[PRAAx] integerMatrix L m) :
    Γ ⊢[PRAAx] integerMatrix (difference L m) m :=
  integer_add (integer_border one m) (integer_neg il)

theorem integer (a : PTm n) (il : Γ ⊢[PRAAx] integerMatrix L m) :
    Γ ⊢[PRAAx] integerMatrix (blend L m a) m :=
  integer_add il (integer_scale a (integer_difference il))

theorem multiple (L m : PTm n) (d : Γ ⊢[PRAAx] dvd s a) :
    Γ ⊢[PRAAx] matEq (blend L m a)
      (matAdd L (scaleMat (natCode s)
        (scaleMat (natCode (quo a s)) (difference L m) m m) m m) m m) m m :=
  matAdd_congr_matEq (matEq_refl L m m) (matEq_trans
    (scaleMat_congr_matEq (rationalEq_of_eq (natCode_congr (factor_of_dvd d)))
      (matEq_refl (difference L m) m m))
    (matEq_symm (scale_product s (quo a s) (difference L m) m m)))

theorem residue (L m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (eq : Γ ⊢[PRAAx] rem a p ≐ one) :
    Γ ⊢[PRAAx] matEq (blend L m a)
      (matAdd (border one m) (scaleMat (natCode p)
        (scaleMat (natCode (quo a p)) (difference L m) m m) m m) m m) m m := by
  let q := quo a p
  have e : Γ ⊢[PRAAx] a ≐ succ (p*q) :=
    (div_mod_at (x := a) (prime_eq_succ_pred hp)).andE₁.eqTrans
      ((congrAdd (.eqRefl _) eq).eqTrans (succ_eq_add_one _).eqSymm)
  have split := matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (natCode_congr e))
    (matEq_refl (difference L m) m m)) (matEq_symm (scale_succ (p*q) (difference L m) m m))
  refine matEq_trans (matAdd_congr_matEq (matEq_refl L m m) split) ?_
  refine matEq_trans ?_ (matAdd_congr_matEq (matEq_refl (border one m) m m)
    (matEq_symm (scale_product p q (difference L m) m m)))
  unfold difference
  ipra_mat_expr

#print axioms integer_difference
#print axioms integer
#print axioms multiple
#print axioms residue

end LeanProofs.IPRA.Analysis.RationalScalarInterpolation

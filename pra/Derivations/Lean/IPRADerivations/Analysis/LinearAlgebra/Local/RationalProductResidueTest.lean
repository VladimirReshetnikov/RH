import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelProductResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence

/-! # A single residue test for a pair of generators

Comparing XY with m times the unit modulo m² computes the error
column W in XY = m(e + mW). Every such witness gives equal keys. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalAlgebraQuotient (scalar)
open RationalBlockTriangular (matAdd)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_add)
open RationalLatticeBox (rectKey rectKey_same rectKey_quotient rectQuotient)
open RationalMatrixAlgebra (matEq_refl matEq_symm matEq_trans)
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation (nat_scale_mul)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D m X Y G W : PTm n}

theorem product_residue_test (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hm : Γ ⊢[PRAAx] le one m) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (eq : Γ ⊢[PRAAx] rectKey (algMul E d X Y) d one (m*m) ≐
      rectKey (scaleMat (natCode m) e d one) d one (m*m)) :
    let W := rectQuotient (m*m) (algMul E d X Y) (scaleMat (natCode m) e d one) d one
    Γ ⊢[PRAAx] productResidue E e d m m X Y (matAdd e (scaleMat (natCode m) W d one) d one) W := by
  intro W
  have c := ord.andE₁.andE₁
  have ie := ord.andE₂.andE₂.andE₁
  have q := rectKey_quotient (Common.one_le_mul m m hm hm)
    (integer_product ord.andE₂.andE₁ ix iy) (integer_scale m ie) eq
  have div := matEq_trans q.andE₂ (matEq_symm (nat_scale_mul m m W d one))
  unfold productResidue
  refine ipra_and [ix,iy,integer_add ie (integer_scale m q.andE₁),q.andE₁,?_,matEq_refl _ _ _]
  ipra_alg_expr c with [div]
  linear_combination div

theorem product_residue_key (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] productResidue E e d m m X Y G W) :
    Γ ⊢[PRAAx] rectKey (algMul E d X Y) d one (m*m) ≐
      rectKey (scaleMat (natCode m) e d one) d one (m*m) := by
  unfold productResidue at h
  ipra_rcases h as ⟨ix,iy,_,iw,xy,err⟩
  have c := ord.andE₁.andE₁
  refine rectKey_same (Common.one_le_mul m m hm hm) (integer_product ord.andE₂.andE₁ ix iy)
    (integer_scale m ord.andE₂.andE₂.andE₁) iw (matEq_trans ?_ (nat_scale_mul m m W d one))
  ipra_alg_expr c with [xy,err]
  linear_combination xy + scalar c (natCode m) * err

#print axioms product_residue_test
#print axioms product_residue_key

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRegularValuation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # Local integrality of regular trace adjoints

The trace adjoint transposes blocks and applies the algebra involution to their
coordinates. Thus it preserves every lower valuation bound, even at a prime
dividing the discriminant of the trace form. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat blk_starAdjoint_of_isBlockAlgMat)
open RationalBlockSchur (blk blk_at)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalDivision (rationalEq_of_eq)
open RationalIntegralBlocks (integerBasis subst_integerBasis integral_of_integer)
open RationalKroneckerProduct (kron_quo_lt)
open RationalLocalDefect (integralRect_subMat)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (rectMetricAdjoint)
open RationalPrimeSumFloor (subst_atLeast floor_of_equal)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol isStarAlg subst_isStarAlg basisTraceGram
  subst_basisTraceGram starAdjoint subst_starAdjoint starAdjoint_eq_rectMetricAdjoint blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h C u v A i j : PTm n} {s : ZT n}
variable (hp : Γ ⊢[PRAAx] prime p)
    (basis : Γ ⊢[PRAAx] integerBasis E h) (hh : Γ ⊢[PRAAx] le one h)
    (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (ic : Γ ⊢[PRAAx] integerMatrix C h) (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (reg : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)

include hp basis hh unit ic star nz reg

theorem block_bound_star_adjoint (va : Γ ⊢[PRAAx] bound p A (u*h) (v*h) s)
    (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] bound p (blk (starAdjoint (basisTraceGram E C h) A u v h) i j h) h h s := by
  have z : Γ ⊢[PRAAx] integralRect p (stdCol h zero) h one :=
    integralRect_subMat p (identityMat h) zero zero h one h h (Order.le_of_eq (zero_add h))
      (le_trans (Order.le_of_eq (zero_add one)) hh) (integralRect_identityMat p h hp)
  have coords := of_equal hp (matMul_congr_right (blk A j i h) h h one unit)
    (integral_right hp (block_bound hp va hj hi) z)
  exact of_equal hp (blk_starAdjoint_of_isBlockAlgMat star nz reg hi hj)
    (regRep_bound hp basis (integral_left hp (integral_of_integer hp ic) coords))

theorem bound_star_adjoint (va : Γ ⊢[PRAAx] bound p A (u*h) (v*h) s) :
    Γ ⊢[PRAAx] bound p (starAdjoint (basisTraceGram E C h) A u v h) (v*h) (u*h) s := by
  unfold bound boundRow
  ipra_enter [hr,hc] with [hp,basis,hh,unit,ic,star,nz,reg,va] using [subst_prime,subst_integerBasis,
    subst_matEq,subst_stdCol,subst_integerMatrix,subst_isStarAlg,subst_nonzero,subst_determinant,
    subst_basisTraceGram,subst_isBlockAlgMat,subst_bound,subst_starAdjoint,subst_atLeast,subst_cell]
  ipra_scope [r,c] sh Δ shifting [A,E,C,h,u,v]
  have part := block_bound_star_adjoint hp basis hh unit ic star nz reg va
    (kron_quo_lt hr) (kron_quo_lt hc)
  have dr := div_mod_at (x := r) (Common.pos_of_one_le hh)
  have dc := div_mod_at (x := c) (Common.pos_of_one_le hh)
  have ri := dr.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  have cj := dc.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  refine floor_of_equal _ _ _ _ hp ?_ (cell_bound part dr.andE₂ dc.andE₂)
  let B := starAdjoint (basisTraceGram E' C' h') A' u' v' h'
  exact rationalEq_of_eq ((cell_congr (.eqRefl B) ri cj).eqTrans
    (blk_at _ _ _ _ _ _ dr.andE₂ dc.andE₂).eqSymm)

theorem integral_star_adjoint (ia : Γ ⊢[PRAAx] integralRect p A (u*h) (v*h)) :
    Γ ⊢[PRAAx] integralRect p (starAdjoint (basisTraceGram E C h) A u v h) (v*h) (u*h) :=
  integral_of_bound hp (wellFormedRect_matMul _ _ _ _ _)
    (bound_star_adjoint hp basis hh unit ic star nz reg (of_integral hp ia))

theorem integral_rect_adjoint (ia : Γ ⊢[PRAAx] integralRect p A (u*h) (v*h)) :
    let H := basisTraceGram E C h
    Γ ⊢[PRAAx] integralRect p
      (rectMetricAdjoint (blockMetric H u h) (blockMetric H v h) A (u*h) (v*h)) (v*h) (u*h) := by
  intro H
  exact integralRect_congr_matEq p _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matEq_symm (starAdjoint_eq_rectMetricAdjoint H A u v h nz))
    (integral_star_adjoint hp basis hh unit ic star nz reg ia)

#print axioms block_bound_star_adjoint
#print axioms bound_star_adjoint
#print axioms integral_star_adjoint
#print axioms integral_rect_adjoint

end LeanProofs.IPRA.Analysis.RationalMatrixValuation

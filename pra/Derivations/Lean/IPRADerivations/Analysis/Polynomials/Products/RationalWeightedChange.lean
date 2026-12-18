import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedGraph
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDuality
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalOptimalCarry

/-! # Local multipliers on both factors of a rational change of coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (transpose)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_refl)
open RationalIntegralColumns (weightedTail weightedRow subst_weightedTail)
open RationalLocalDuality (scaleMat_transpose)
open RationalLocalInversion (scaleMat subst_scaleMat integral_scale_at scaleMat_mul_right
  scaleMat_mul_left scaleMat_scaleMat wellFormedRect_scaleMat scaleMat_congr_matEq)
open RationalLocalOptimalCarry (integralRect_transpose)
open RationalMatrixAlgebra
open RationalWeightedLocal (subst_weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a w A B h m k d : PTm n}

theorem scaled_product (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] integralRect p (scaleMat a A h m) h m)
    (dst : Γ ⊢[PRAAx] integralRect p (scaleMat w B m k) m k) :
    Γ ⊢[PRAAx] integralRect p (scaleMat (multiply w a) (matMul A B h m k) h k) h k := by
  refine integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (matEq_symm ?_) (integralRect_matMul _ _ _ _ _ _ hp src dst)
  exact matEq_trans (scaleMat_mul_left _ _ _ _ _ _) (matEq_trans
    (scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_mul_right _ _ _ _ _ _))
    (scaleMat_scaleMat _ _ _ _ _))

theorem weighted_change_scaled (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] weightedTail p a A h zero m d)
    (dst : Γ ⊢[PRAAx] integralRect p (scaleMat w B m k) m k) :
    Γ ⊢[PRAAx] weightedTail p (multiply w a) (changeTable A B h m k d) h zero k d := by
  unfold weightedTail weightedRow RationalWeightedLocal.coefficients
  ipra_enter [hi,hj,_low,hu] with [hp,src,dst] using [subst_prime,subst_weightedTail,
    subst_integralRect,subst_scaleMat,subst_multiply,subst_weighted,subst_entry,subst_cell,subst_changeTable]
  have prod := scaled_product hp (weighted_slice src hu) dst
  exact RationalWeightedLocal.congr _ (.eqRefl _) (changeTable_at _ _ _ hi hj hu)
    (integral_scale_at prod hi hj)

theorem weighted_change_transpose (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] weightedTail p a A h zero m d)
    (dst : Γ ⊢[PRAAx] integralRect p (scaleMat w B k m) k m) :
    Γ ⊢[PRAAx] weightedTail p (multiply w a) (changeTable A (transpose B k m) h m k d) h zero k d :=
  weighted_change_scaled hp src (integralRect_congr_matEq _ _ _ _ _ hp
    (wellFormedRect_scaleMat _ _ _ _) (matEq_symm (scaleMat_transpose _ _ _ _))
    (integralRect_transpose _ _ _ _ dst))

#print axioms scaled_product
#print axioms weighted_change_scaled
#print axioms weighted_change_transpose

end LeanProofs.IPRA.Analysis.RationalGraphColumns

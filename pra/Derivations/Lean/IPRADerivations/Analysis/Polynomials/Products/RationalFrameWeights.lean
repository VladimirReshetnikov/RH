import IPRADerivations.Analysis.Polynomials.Products.RationalProductResponse
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedDot

/-! # Weighted polynomial maps on a fixed basis

A bound for a coordinate table on the inverse basis can be checked
before multiplication by the outer polynomial matrix. The two bounds
multiply. The identity used here holds for rectangular tables. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalDivision (rationalEq_refl)
open RationalFullRankSolver (leftInverse subst_leftInverse)
open RationalIntegralColumns (weightedTail weightedRow weighted_at subst_weightedTail)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at integral_scale_at
  wellFormedRect_scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalPolynomialMatrix (product product_response)
open RationalWeightedLocal (weighted subst_weighted)
open RationalWeightedDot (product_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p a b A D F T h l m d u : PTm n}

theorem weighted_slice (src : Γ ⊢[PRAAx] weightedTail p a A h zero m d)
    (hu : Γ ⊢[PRAAx] lt u (succ d)) :
    Γ ⊢[PRAAx] integralRect p (scaleMat a (slice A h m u) h m) h m := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [src,hu] using [subst_weightedTail,subst_integral,subst_cell,
    subst_scaleMat,subst_slice]
  refine RationalIntegralBuffers.transfer _ (scaleMat_at _ _ _ _ _ _ hi hj) ?_
  exact RationalWeightedLocal.congr _ (.eqRefl _) (slice_at _ _ hi hj)
    (RationalWeightedLocal.get _ _ _ _ _ (weighted_at src hi hj (zero_le _)) hu)

theorem weighted_inverse (src : Γ ⊢[PRAAx] onFrame p b D F l m d) :
    Γ ⊢[PRAAx] weightedTail p b (changeTable D (leftInverse F m m) l m m d) l zero m d := by
  unfold weightedTail weightedRow RationalWeightedLocal.coefficients
  ipra_enter [hi,hj,_low,hu] with [src] using [subst_onFrame,subst_weighted,subst_entry,subst_cell,
    subst_changeTable,subst_leftInverse]
  ipra_specialize src at (var 0) as e with [hu] using [onFrame,subst_integralRect,subst_scaleMat,
    subst_matMul,subst_slice,subst_leftInverse]
  exact RationalWeightedLocal.congr _ (.eqRefl _) (changeTable_at _ _ _ hi hj hu)
    (integral_scale_at e hi hj)

theorem onFrame_of_response (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] response A D (leftInverse F m m) h m m d)
    (src : Γ ⊢[PRAAx] weightedTail p a A h zero m d) :
    Γ ⊢[PRAAx] onFrame p a D F h m d := by
  unfold onFrame
  ipra_enter [hu] with [hp,src] using [AnalyticNumberTheory.Fermat.subst_prime,subst_weightedTail]
  have eq := act.allOpen.wk.impE hu
  simp only [Syn.shift,subst_leftInverse] at eq
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm eq))
    (weighted_slice src hu)

theorem product_of_inverse (hp : Γ ⊢[PRAAx] prime p)
    (test : Γ ⊢[PRAAx] weightedTail p a (product T (changeTable D (leftInverse F m m) l m m d)
      d h l m) h zero m (d+d)) :
    Γ ⊢[PRAAx] onFrame p a (product T D d h l m) F h m (d+d) := by
  have same : Γ ⊢[PRAAx] responseValues (changeTable D (leftInverse F m m) l m m d)
      D (leftInverse F m m) l m m d :=
    .allI (.impI (.allI (.impI (.allI (.eqRefl _)))))
  exact onFrame_of_response hp (product_response T h (le_refl m) same) test

theorem product_onFrame (hp : Γ ⊢[PRAAx] prime p)
    (outer : Γ ⊢[PRAAx] weightedTail p a T h zero l d)
    (inner : Γ ⊢[PRAAx] onFrame p b D F l m d) :
    Γ ⊢[PRAAx] onFrame p (multiply a b) (product T D d h l m) F h m (d+d) :=
  product_of_inverse hp (product_tail hp outer (weighted_inverse inner))

#print axioms weighted_slice
#print axioms weighted_inverse
#print axioms product_onFrame

end LeanProofs.IPRA.Analysis.RationalGraphColumns

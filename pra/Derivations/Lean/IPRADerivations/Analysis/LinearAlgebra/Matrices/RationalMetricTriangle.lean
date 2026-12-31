import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSquaredBounds

/-! # Metric triangle inequality with rational radii

The bounds on the two squared lengths have a common nonnegative factor.
Keeping that factor under the square root permits zero and nonsquare
values, with no division by either radius. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalSumOperator

open_ipra
open RationalAlgebra (multiply_congr add_congr multiply_commutative multiply_add)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (add multiply)
open RationalBlockTriangular (matAdd)
open RationalDivision (rationalEq_of_eq rationalEq_symm)
open RationalGaussianEmbedding (scalarZero)
open RationalNaturalProducts (multiply_shuffle)
open RationalNonnegativeFiniteSums (product_nonnegative)
open RationalOrderLaws (rationalLE_of_rationalEq rationalLE_add_nonneg rationalLE_mul_nonneg)
open RationalPositiveDefiniteEquivalence (quadForm_add_expand)
open RationalPositiveDefiniteInverse (quadForm bilinearForm metric_cauchy_schwarz)
open RationalSquaredBounds (le_of_squares)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G m u v a b q : PTm n}

theorem rational_mixed_bound (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (hq : Γ ⊢[PRAAx] rationalLE scalarZero q)
    (na : Γ ⊢[PRAAx] rationalLE scalarZero a) (nb : Γ ⊢[PRAAx] rationalLE scalarZero b)
    (ha : Γ ⊢[PRAAx] rationalLE (quadForm G u m) (multiply q (multiply a a)))
    (hb : Γ ⊢[PRAAx] rationalLE (quadForm G v m) (multiply q (multiply b b))) :
    Γ ⊢[PRAAx] rationalLE (bilinearForm G u v m) (multiply q (multiply a b)) := by
  apply le_of_squares (product_nonnegative _ _ hq (product_nonnegative _ _ na nb))
  have cs := metric_cauchy_schwarz G u v m gs gp
  have prod := rationalLE_mul_nonneg cs.andE₁ cs.andE₂.andE₁ ha hb
  refine transitive cs.andE₂.andE₂ (rationalLE_congr (.eqRefl _) ?_ prod)
  exact ipra_chain [multiply_shuffle _ _ _ _, multiply_congr (.eqRefl _) (multiply_shuffle _ _ _ _),
    multiply_shuffle _ _ _ _]

theorem rational_triangle (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (hq : Γ ⊢[PRAAx] rationalLE scalarZero q)
    (na : Γ ⊢[PRAAx] rationalLE scalarZero a) (nb : Γ ⊢[PRAAx] rationalLE scalarZero b)
    (ha : Γ ⊢[PRAAx] rationalLE (quadForm G u m) (multiply q (multiply a a)))
    (hb : Γ ⊢[PRAAx] rationalLE (quadForm G v m) (multiply q (multiply b b))) :
    Γ ⊢[PRAAx] rationalLE (quadForm G (matAdd u v m one) m)
      (multiply q (multiply (add a b) (add a b))) := by
  have ab := rational_mixed_bound gs gp hq na nb ha hb
  have ba := rational_mixed_bound gs gp hq nb na hb ha
  have total := rationalLE_add_nonneg (rationalLE_add_nonneg ha ab) (rationalLE_add_nonneg ba hb)
  refine rationalLE_of_rationalEq (rationalEq_symm (quadForm_add_expand _ _ _ _))
    (rationalEq_of_eq (Prf.eqSymm ?_)) total
  have row (x : PTm n) : Γ ⊢[PRAAx] multiply q (multiply (add a b) x) ≐
      add (multiply q (multiply x a)) (multiply q (multiply x b)) :=
    (multiply_congr (.eqRefl _) ((multiply_commutative _ _).eqTrans (multiply_add _ _ _))).eqTrans
      (multiply_add _ _ _)
  exact ipra_chain [multiply_congr (.eqRefl _) (multiply_add _ _ _), multiply_add _ _ _,
    add_congr (row a) (row b)]

#print axioms rational_mixed_bound
#print axioms rational_triangle

end LeanProofs.IPRA.Analysis.RationalSumOperator

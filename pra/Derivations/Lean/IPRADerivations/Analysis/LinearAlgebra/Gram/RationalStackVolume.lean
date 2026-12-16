import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrthogonalDeterminant

/-! # Equal Gram matrices give equal absolute determinants

Compare the squares after clearing positive denominators. This works
for singular matrices as well as invertible ones. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open GaussianRationalL1 (scalarAbs scalar_abs_represents)
open GaussianRationalMetric (comparison_to_cleared comparison_of_cleared)
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq rationalLE denominator_positive eq_le)
open RationalArithmetic (multiply multiply_value represents)
open RationalBlockTriangular (determinant_transpose)
open RationalDivision (rationalEq_symm rationalEq_trans rationalEq_multiply_congr rationalEq_refl)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalRepresentations (represents_self)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y A B d : PTm n}

theorem abs_le_of_square_le (bound : Γ ⊢[PRAAx] rationalLE (multiply x x) (multiply y y)) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs x) (scalarAbs y) := by
  have sq (z : PTm n) : Γ ⊢[PRAAx] represents (multiply z z)
      (ZT.ofNat (zabs (numeratorOf z)*zabs (numeratorOf z))) (denominatorOf z*denominatorOf z) := by
    refine GaussianRationalHorner.scalar_congr (.eqRefl _) ?_ (.eqRefl _) (multiply_value z z)
    apply ZT.derive
    rw [ZT.toZ_mul, ZT.toZ_ofNat, zabs_sq]
  have clear := comparison_to_cleared _ _ _ _ _ _ (sq x) (sq y) bound
  refine comparison_of_cleared _ _ _ _ _ _ (denominator_positive x) (denominator_positive y)
    (scalar_abs_represents x _ _ (represents_self x)) (scalar_abs_represents y _ _ (represents_self y)) ?_
  exact Common.le_of_sq_le (le_congr (by ipra_ring) (by ipra_ring) clear)

theorem abs_eq_of_square_eq (eq : Γ ⊢[PRAAx] rationalEq (multiply x x) (multiply y y)) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs x) (scalarAbs y) :=
  RationalArgmin.antisymm (abs_le_of_square_le (eq_le eq))
    (abs_le_of_square_le (eq_le (rationalEq_symm eq)))

theorem gram_square (X d : PTm n) : Γ ⊢[PRAAx] rationalEq (determinant (metricGram (identityMat d) X d d) d)
    (multiply (determinant X d) (determinant X d)) := by
  have gram := matMul_congr_left X d d d (matMul_id_right (Γ := Γ) (transpose X d d) d d)
  exact rationalEq_trans (determinant_congr_matEq _ _ d gram) (rationalEq_trans
    (determinant_matMul _ X d) (rationalEq_multiply_congr (determinant_transpose X d) (rationalEq_refl _)))

theorem square_of_gram (eq : Γ ⊢[PRAAx] matEq (metricGram (identityMat d) A d d)
    (metricGram (identityMat d) B d d) d d) :
    Γ ⊢[PRAAx] rationalEq (multiply (determinant A d) (determinant A d))
      (multiply (determinant B d) (determinant B d)) :=
  rationalEq_trans (rationalEq_symm (gram_square A d))
    (rationalEq_trans (determinant_congr_matEq _ _ d eq) (gram_square B d))

theorem nonzero_of_gram (nz : Γ ⊢[PRAAx] nonzero (determinant A d))
    (eq : Γ ⊢[PRAAx] matEq (metricGram (identityMat d) A d d)
      (metricGram (identityMat d) B d d) d d) :
    Γ ⊢[PRAAx] nonzero (determinant B d) := by
  have sq := (nonzero_multiply_iff _ _).iffMpr (.andI nz nz)
  exact ((nonzero_multiply_iff _ _).iffMp
    (nonzero_of_rationalEq sq (rationalEq_symm (square_of_gram eq)))).andE₁

theorem volume_of_gram (eq : Γ ⊢[PRAAx] matEq (metricGram (identityMat d) A d d)
    (metricGram (identityMat d) B d d) d d) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant A d)) (scalarAbs (determinant B d)) :=
  abs_eq_of_square_eq (square_of_gram eq)

#print axioms nonzero_of_gram
#print axioms abs_le_of_square_le
#print axioms abs_eq_of_square_eq
#print axioms volume_of_gram

end LeanProofs.IPRA.Analysis.RationalMetricGraph

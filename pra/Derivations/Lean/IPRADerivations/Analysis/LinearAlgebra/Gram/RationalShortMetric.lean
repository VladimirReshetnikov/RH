import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalShortFactor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixDenominator
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # A nonzero integral column of bounded quadratic cost

For TᵀT ≤ G ≤ a TᵀT, use the short image under the cleared matrix bT.
Its height bound gives a squared Euclidean length bound. Cancelling b²
leaves cost at most a m C in the original metric. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open LeanProofs.IPRA.Order (zero_lt_one)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_order natCode_nonnegative
  natCode_multiply)
open RationalArgmin (rationalLE rationalEq transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalColumnHeight (height entries_height)
open RationalDeterminantOrder (factor_nonzero factor_square_bound)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalEmbeddedLength (diagonal column_at)
open RationalIntegralBlocks (integerRect)
open RationalLiftChainExchange (metricGram_scale_basis)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixDenominator (clear subst_clear)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrderLaws (cancel_positive_rationalLE rationalLE_of_rationalEq rationalLE_of_rationalEq_left)
open RationalOrthogonalBasis (vecZero)
open RationalPositiveDefiniteEquivalence (loewnerLe loewnerLe_at quadForm_congr_matEq
  quadForm_metricGram quadForm_scaleMat)
open RationalPositiveDefiniteInverse (quadForm ratInv)
open RationalPrimeValuation (nonzero)
open RationalRepresentationOrder (positive_natCode_of_pos)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T G v a m b C : PTm n}

theorem euclidean_height (X m : PTm n) :
    Γ ⊢[PRAAx] rationalLE (quadForm (identityMat m) X m) (natCode (m*(height X m*height X m))) := by
  have cap := diagonal (Γ := Γ) zero_lt_one (column_at (entries_height X m) zero_lt_one)
  have unit := matMul_id_right (Γ := Γ) (transpose X m one) one m
  exact rationalLE_of_rationalEq_left
    (matEq_at (matMul_congr_left X one m one (matEq_symm unit)) zero_lt_one zero_lt_one) cap

theorem cost_of_cleared_height (hb : Γ ⊢[PRAAx] le one b)
    (small : let Y := matMul (scaleMat (natCode b) T m m) v m m one
      Γ ⊢[PRAAx] le (height Y m * height Y m) (b*b*C)) :
    Γ ⊢[PRAAx] rationalLE (quadForm (metricGram (identityMat m) T m m) v m) (natCode (m*C)) := by
  let A := scaleMat (natCode b) T m m
  let D := metricGram (identityMat m) T m m
  let Y := matMul A v m m one
  have cap := transitive (euclidean_height Y m) (natCode_order _ _ (mul_le_mul_left m small))
  have gram := matEq_trans (metricGram_scale_basis (Γ := Γ) (identityMat m) (natCode b) T m m)
    (scaleMat_congr_matEq (rationalEq_of_eq (natCode_multiply b b)) (matEq_refl D m m))
  have lhs : Γ ⊢[PRAAx] rationalEq (quadForm (identityMat m) Y m)
      (multiply (natCode (b*b)) (quadForm D v m)) :=
    ipra_chain rationalEq_trans [rationalEq_symm (quadForm_metricGram (identityMat m) A v m m),
      quadForm_congr_matEq gram, quadForm_scaleMat _ _ _ _]
  have rhs : Γ ⊢[PRAAx] multiply (natCode (b*b)) (natCode (m*C)) ≐ natCode (m*(b*b*C)) :=
    (natCode_multiply _ _).eqTrans (natCode_congr (by ipra_ring))
  exact cancel_positive_rationalLE (positive_natCode_of_pos (Common.one_le_mul b b hb hb))
    (rationalLE_of_rationalEq lhs (rationalEq_of_eq rhs.eqSymm) cap)

theorem cost_of_factor {D H : PTm n} (upper : Γ ⊢[PRAAx] loewnerLe G (scaleMat (natCode a) D m m) m)
    (cost : Γ ⊢[PRAAx] rationalLE (quadForm D v m) (natCode H)) :
    Γ ⊢[PRAAx] rationalLE (quadForm G v m) (natCode (a*H)) :=
  transitive (loewnerLe_at upper)
    (rationalLE_of_rationalEq (rationalEq_symm (quadForm_scaleMat _ _ _ _))
      (rationalEq_of_eq (natCode_multiply _ _))
      (multiply_monotone _ _ _ (natCode_nonnegative a) cost))

def shortColumn (T m : PTm n) := shortInput T m (clear T m m)

ipra_subst shortColumn [subst_shortInput,subst_clear]

theorem short_column_of_det (hm : Γ ⊢[PRAAx] le one m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T m))
    (det : Γ ⊢[PRAAx] rationalLE (multiply (determinant T m) (determinant T m)) (natCode (pw C m)))
    (upper : Γ ⊢[PRAAx] loewnerLe G (scaleMat (natCode a) (metricGram (identityMat m) T m m) m m) m) :
    let u := shortColumn T m
    Γ ⊢[PRAAx] integerRect u m one ⋏ neg (vecZero u m) ⋏
      rationalLE (quadForm G u m) (natCode (a*(m*C))) := by
  have hb := RationalMatrixDenominator.positive (Γ := Γ) T m m
  have it := RationalMatrixDenominator.integer (Γ := Γ) T m m
  ipra_rcases short_input hm hb nz it det as ⟨iu,live,small⟩
  exact .andI iu (.andI live (cost_of_factor upper (cost_of_cleared_height hb small)))

theorem short_metric (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] le one C)
    (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (inv : Γ ⊢[PRAAx] integerMatrix (scaleMat (natCode C) (ratInv G m) m m) m)
    (lower : Γ ⊢[PRAAx] loewnerLe (metricGram (identityMat m) T m m) G m)
    (upper : Γ ⊢[PRAAx] loewnerLe G (scaleMat (natCode a) (metricGram (identityMat m) T m m) m m) m) :
    let u := shortColumn T m
    Γ ⊢[PRAAx] integerRect u m one ⋏ neg (vecZero u m) ⋏
      rationalLE (quadForm G u m) (natCode (a*(m*C))) :=
  short_column_of_det hm (factor_nonzero sg pg upper) (factor_square_bound hc sg pg inv lower) upper

#print axioms euclidean_height
#print axioms cost_of_cleared_height
#print axioms cost_of_factor
#print axioms subst_shortColumn
#print axioms short_column_of_det
#print axioms short_metric

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum

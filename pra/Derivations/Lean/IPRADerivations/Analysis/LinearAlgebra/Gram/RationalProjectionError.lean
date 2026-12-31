import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedLattice
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSingleBlock
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricLeftInverse

/-! # Rounding along a line

Subtracting a multiple of v leaves the orthogonal component unchanged.
The extra squared error is the squared coefficient error times vᵀGv.
This applies to any rational approximation to the coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalProjectionDual

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (multiply_monotone_right)
open RationalArgmin (rationalEq rationalLE reflexive)
open RationalArithmetic (add multiply)
open RationalBlockTriangular (matMul_zero_pair_left)
open RationalDivision (subtract subtract_congr positive rationalEq_of_eq rationalEq_trans
  rationalEq_symm rationalEq_add_congr rationalEq_multiply_one_left)
open RationalGaussianEmbedding (scalarOne)
open RationalGramPullback (metricGram_congr_matEq)
open RationalIndependentColumns (metricLeft subst_metricLeft metric_right)
open RationalLiftChainExchange (metricGram_scale_basis)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_at scaleMat_eq_mul_right)
open RationalMatrixTraceAndProjectors (metricGram metricProjector metricComplementProjector
  metricProjector_mul_V metricComplement_mul_V metricProjector_pythagoras
  matSub matSub_at matSub_congr_matEq matSub_zero_right matMul_sub_right)
open RationalOrderLaws (rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right)
open RationalOrthogonalBasis (vecZero quadForm_pos_or_vecZero)
open RationalPositiveDefiniteInverse (quadForm quadForm_congr_vec)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSingleBlock (single single_at one_by_one)
open RationalSymmetricFactorization (symmetric positivePivots)
open private positive_metricGram_1x1 from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {G v m : PTm n}

def coefficient (G v y m : PTm n) :=
  cell (matMul (metricLeft G v m one) y one m one) zero zero

ipra_subst coefficient [subst_cell,subst_matMul,subst_metricLeft]

theorem line_error (y a : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G v m one) one)) :
    Γ ⊢[PRAAx] matEq
      (matMul (metricProjector G v m one) (matSub y (scaleMat a v m one) m one) m m one)
      (scaleMat (subtract (coefficient G v y m) a) v m one) m one := by
  let B := matMul (metricLeft G v m one) y one m one
  let t := subtract (coefficient G v y m) a
  have diff : Γ ⊢[PRAAx] matEq (matSub B (single a) one one) (single t) one one :=
    one_by_one (rationalEq_of_eq (ipra_chain [
      matSub_at B (single a) one one zero zero (le_refl one) (le_refl one),
      subtract_congr (.eqRefl _) (single_at a), ← single_at t]))
  have along := matEq_symm (matMul_replace_left y one (metric_right (Γ := Γ) G v m one))
  have fixed := matEq_trans (matMul_congr_right (metricProjector G v m one) m m one
    (scaleMat_eq_mul_right a v m one)) (matMul_replace_left (single a) one (metricProjector_mul_V G v m one nz))
  exact ipra_chain matEq_trans with matEq_symm [matMul_sub_right _ _ _ _ _ _,
    matSub_congr_matEq along fixed, ← matMul_sub_right v B (single a) m one one,
    matMul_congr_right v m one one diff, ← scaleMat_eq_mul_right t v m one]

theorem complement_error (y a : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G v m one) one)) :
    let P := metricComplementProjector G v m one
    Γ ⊢[PRAAx] matEq (matMul P (matSub y (scaleMat a v m one) m one) m m one)
      (matMul P y m m one) m one := by
  intro P
  have kill := matEq_trans (matMul_congr_right P m m one (scaleMat_eq_mul_right a v m one))
    (matMul_zero_pair_left (single a) one (metricComplement_mul_V G v m one nz))
  exact ipra_chain matEq_trans [matMul_sub_right _ _ _ _ _ _,
    matSub_congr_matEq (matEq_refl _ _ _) kill, matSub_zero_right _ _ _]

theorem error_decomposition (y a : PTm n) (sg : Γ ⊢[PRAAx] symmetric G m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G v m one) one)) :
    let t := subtract (coefficient G v y m) a
    let P := metricComplementProjector G v m one
    Γ ⊢[PRAAx] rationalEq (quadForm G (matSub y (scaleMat a v m one) m one) m)
      (add (multiply (multiply t t) (quadForm G v m)) (quadForm G (matMul P y m m one) m)) := by
  intro t P
  have gram := matEq_trans (metricGram_congr_matEq (matEq_refl G m m) (line_error y a nz))
    (metricGram_scale_basis G t v m one)
  have along := rationalEq_trans (matEq_at gram (le_refl one) (le_refl one))
    (rationalEq_of_eq (scaleMat_at (multiply t t) (metricGram G v m one) one one zero zero
      (le_refl one) (le_refl one)))
  exact rationalEq_trans (metricProjector_pythagoras G v _ m one sg nz)
    (rationalEq_add_congr along (quadForm_congr_vec (complement_error y a nz)))

theorem error_le (y a : PTm n) (sg : Γ ⊢[PRAAx] symmetric G m)
    (pg : Γ ⊢[PRAAx] positivePivots G m) (live : Γ ⊢[PRAAx] neg (vecZero v m))
    (small : let t := subtract (coefficient G v y m) a
      Γ ⊢[PRAAx] rationalLE (multiply t t) scalarOne) :
    let P := metricComplementProjector G v m one
    Γ ⊢[PRAAx] rationalLE (quadForm G (matSub y (scaleMat a v m one) m one) m)
      (add (quadForm G v m) (quadForm G (matMul P y m m one) m)) := by
  have pos : Γ ⊢[PRAAx] positive (quadForm G v m) :=
    (quadForm_pos_or_vecZero G v m sg pg).orE (.botE _ (live.wk.impE .hyp0)) .hyp0
  have split := error_decomposition y a sg (positive_metricGram_1x1 sg pos).andE₂
  have cap := rationalLE_of_rationalEq_right (rationalEq_multiply_one_left (quadForm G v m))
    (multiply_monotone_right _ _ _ (le_of_lt pos) small)
  exact rationalLE_of_rationalEq_left (rationalEq_symm split) (add_monotone _ _ _ _ cap (reflexive _))

#print axioms subst_coefficient
#print axioms line_error
#print axioms complement_error
#print axioms error_decomposition
#print axioms error_le

end LeanProofs.IPRA.Analysis.RationalProjectionDual

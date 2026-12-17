import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedInvertible

/-! # Compare the minors computed by two inverse charts -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open PairedDiscriminants (magnitude subst_magnitude)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalBlockMatrices (blockDiagMat determinant_blockDiag_id_right)
open RationalBlockRank (absolute_power)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq wellFormedRect_scaleMat)
open RationalStarAlgebraTraceForm (blockMetric determinant_blockMetric)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram
open PairedDiscriminants.TracePair (productMinor)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_multiply_congr rationalEq_of_eq rationalEq_refl)
open RationalIntegralBlocks (integerRect integer_rect_of_matEq integer_vcat integer_neg)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (natCode_inj)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T h t d p N : PTm n}

theorem weighted_product (x : Coordinates n) (F : PTm n)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(t*h+t*h))
    (it : Γ ⊢[PRAAx] integerMatrix T h) :
    let r := t*h
    let y := x.weighted T t h d
    let X := x.pulled F p h d r
    let Y := y.pulled F p h d r
    (Γ ⊢[PRAAx] nonzero (determinant (y.chart p h d r) d)) →
    (Γ ⊢[PRAAx] integerRect (matMul x.constraint X r d (r+h)) r (r+h)) →
    (Γ ⊢[PRAAx] integerRect (scaleMat (natCode N) (matMul x.negPart X h d (r+h)) h (r+h)) h (r+h)) →
    (Γ ⊢[PRAAx] integerMatrix (y.products Y N h r d) (r+h) ⋏
      productMinor (y.products Y N h r d) t h ≐
        productMinor (x.products X N h r d) t h * pw (magnitude (determinant T h)) t) := by
  intro r y X Y nz top bot
  let q := r+h
  let W := blockMetric T t h
  let U := blockDiagMat W (identityMat h) r h
  let M := x.products X N h r d
  let M' := y.products Y N h r d
  have eq := x.weighted_pulled F dim nz
  have ht := integer_rect_of_matEq (wellFormedRect_matMul _ _ _ _ _)
    (matMul_congr_right y.constraint r d q eq) (x.weighted_top it top)
  have hb := integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_refl _) (matMul_congr_right y.negPart h d q eq)) bot
  have im : Γ ⊢[PRAAx] integerMatrix M q := integer_vcat top (integer_neg bot)
  have im' : Γ ⊢[PRAAx] integerMatrix M' q := integer_vcat ht (integer_neg hb)
  refine .andI im' ?_
  have mul := rationalEq_trans (determinant_congr_matEq _ _ q (x.weight_products N T eq))
    (determinant_matMul U M q)
  have det := rationalEq_trans (determinant_blockDiag_id_right (Γ := Γ) W r h)
    (determinant_blockMetric T t h)
  have size := rationalEq_trans (abs_congr det)
    (absolute_power t (abs_integer _ (determinant_denominator_one _ _ it)))
  have width : Γ ⊢[PRAAx] (t+one)*h ≐ t*h+h := by ipra_ring
  unfold productMinor
  ipra_rw [width] using [subst_magnitude,RationalScalarDeterminantGaussianEmbedding.subst_determinant]
  refine Prf.eqTrans ?_ (mul_comm _ _)
  refine natCode_inj (rationalEq_trans (rationalEq_symm (abs_integer _ (determinant_denominator_one M' q im')))
    (rationalEq_trans (abs_congr mul) ?_))
  exact rationalEq_trans (abs_mul _ _) (rationalEq_trans
    (rationalEq_multiply_congr size (abs_integer _ (determinant_denominator_one M q im)))
    (rationalEq_of_eq (natCode_multiply _ _)))

#print axioms weighted_product

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

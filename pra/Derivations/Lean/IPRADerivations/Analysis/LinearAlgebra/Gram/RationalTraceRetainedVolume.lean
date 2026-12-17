import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalModelVolume
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceConstraintWeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBorderPositive

/-! # Absolute determinants of the repeated border and the retained weight -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_congr)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (blockDiagMat)
open RationalBlockRank (absolute_power)
open RationalBlockTriangular (matNeg)
open RationalBorderMetric (symmetric_block)
open RationalBorderScale (abs_natCode)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_trans rationalEq_multiply_congr rationalEq_of_eq)
open RationalLocalInversion (scaleMat determinant_scaleMat)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric determinant_blockMetric)
open RationalSymmetricFactorization (symmetric)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {T j t h M m Z N : PTm n}

private theorem nat_product {a b x y : PTm n}
    (u : Γ ⊢[PRAAx] rationalEq (scalarAbs a) (natCode x))
    (v : Γ ⊢[PRAAx] rationalEq (scalarAbs b) (natCode y)) :
    Γ ⊢[PRAAx] rationalEq (multiply (scalarAbs a) (scalarAbs b)) (natCode (x*y)) :=
  rationalEq_trans (rationalEq_multiply_congr u v) (rationalEq_of_eq (natCode_multiply _ _))

theorem repeated_border (N : PTm n) (it : Γ ⊢[PRAAx] integerMatrix T h)
    (st : Γ ⊢[PRAAx] symmetric T h) :
    let C := scaleMat (natCode N) T h h
    let K := blockDiagMat C C h h
    let Δ := magnitude (determinant T h)
    Γ ⊢[PRAAx] symmetric K (h+h) ⋏
      rationalEq (scalarAbs (determinant K (h+h))) (natCode (pw (pw N h*Δ) two)) := by
  intro C K Δ
  have scale := scale_symmetric (natCode N) st
  have size := rationalEq_trans (abs_congr (determinant_scaleMat (Γ := Γ) (natCode N) T h))
    (rationalEq_trans (abs_mul _ _) (nat_product (absolute_power h (abs_natCode N))
      (abs_integer _ (determinant_denominator_one _ _ it))))
  exact .andI (symmetric_block _ _ h h scale scale) (rationalEq_trans (block_volume C C h h)
    (rationalEq_trans (nat_product size size)
      (rationalEq_of_eq (natCode_congr (Common.pw_two (pw N h*Δ)).eqSymm))))

theorem retained_volume (it : Γ ⊢[PRAAx] integerMatrix T h) (cols : Γ ⊢[PRAAx] j ≐ t*h)
    (size : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant M (j+h))) (natCode (m*pw N h))) :
    let Δ := magnitude (determinant T h)
    let D := blockDiagMat (blockMetric T t h) (matNeg T h h) j h
    (Γ ⊢[PRAAx] matEq Z (matNeg (matMul D M (j+h) (j+h) (j+h)) (j+h) (j+h)) (j+h) (j+h)) →
    (Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant Z (j+h))) (natCode (pw Δ t*((pw N h*Δ)*m)))) := by
  intro Δ D eq
  let U := matMul D M (j+h) (j+h) (j+h)
  let W := blockMetric T t h
  have base := abs_integer _ (determinant_denominator_one _ _ it)
  have lead := rationalEq_trans (abs_congr (rationalEq_of_eq (determinant_congr (.eqRefl W) cols)))
    (rationalEq_trans (abs_congr (determinant_blockMetric T t h)) (absolute_power t base))
  have last := rationalEq_trans (volume_of_gram (gram_neg (identityMat h) T h h)) base
  have weight := rationalEq_trans (block_volume W (matNeg T h h) j h) (nat_product lead last)
  have sign := volume_of_gram (gram_neg (Γ := Γ) (identityMat (j+h)) U (j+h) (j+h))
  have prod := rationalEq_trans (abs_congr (determinant_matMul D M (j+h)))
    (rationalEq_trans (abs_mul _ _) (nat_product weight size))
  exact rationalEq_trans (abs_congr (determinant_congr_matEq _ _ _ eq))
    (rationalEq_trans sign (rationalEq_trans prod (rationalEq_of_eq (natCode_congr (by ipra_ring)))))

#print axioms repeated_border
#print axioms retained_volume

end LeanProofs.IPRA.Analysis.RationalMetricGraph

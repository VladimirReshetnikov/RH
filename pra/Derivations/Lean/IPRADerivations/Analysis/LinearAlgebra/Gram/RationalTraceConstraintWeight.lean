import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceAmbientBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMeasure

/-! # Weight the constraint rows by a block trace matrix -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode_multiply)
open PairedDiscriminants (magnitude)
open PairedDiscriminants.TracePair (frameMinor)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalBlockMatrices (blockDiagMat vcatMat determinant_blockDiag_id_right)
open RationalBlockRank (absolute_power)
open RationalBlockTriangular (matMul_blockDiag_vcat matEq_vcatMat)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq rationalEq_multiply_congr)
open RationalIntegralBlocks (integerRect integer_kron integer_identity integer_mul)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (natCode_inj)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric determinant_blockMetric)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalIntegralBlocks

theorem integer_rect_of_matEq {A B r s : PTm n} (wf : Γ ⊢[PRAAx] wellFormedRect A r s)
    (eq : Γ ⊢[PRAAx] matEq A B r s) (ib : Γ ⊢[PRAAx] integerRect B r s) :
    Γ ⊢[PRAAx] integerRect A r s := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [wf,eq,ib] using [rectTests,subst_prime,subst_integralRect,
    subst_wellFormedRect,subst_matEq,subst_integerRect]
  exact integralRect_congr_matEq _ _ _ _ _ hp wf eq (integral_of_integer hp ib)

end RationalIntegralBlocks

namespace RationalMetricGraph.Coordinates

variable {T Y N h t d : PTm n}

def weighted (x : Coordinates n) (T t h d : PTm n) : Coordinates n :=
  {x with constraint := matMul (blockMetric T t h) x.constraint (t*h) (t*h) d}

theorem weighted_top (x : Coordinates n) (it : Γ ⊢[PRAAx] integerMatrix T h)
    (top : Γ ⊢[PRAAx] integerRect (matMul x.constraint Y (t*h) d (t*h+h)) (t*h) (t*h+h)) :
    Γ ⊢[PRAAx] integerRect (matMul (x.weighted T t h d).constraint Y (t*h) d (t*h+h))
      (t*h) (t*h+h) :=
  RationalIntegralBlocks.integer_rect_of_matEq (wellFormedRect_matMul _ _ _ _ _)
    (matMul_assoc _ _ _ _ _ _ _) (integer_mul (integer_kron (integer_identity t) it) top)

theorem weighted_minor (x : Coordinates n) (hn : Γ ⊢[PRAAx] le one N)
    (it : Γ ⊢[PRAAx] integerMatrix T h)
    (top : Γ ⊢[PRAAx] integerRect (matMul x.constraint Y (t*h) d (t*h+h)) (t*h) (t*h+h))
    (bot : Γ ⊢[PRAAx] integerRect (matMul x.negPart Y h d (t*h+h)) h (t*h+h)) :
    let r := t*h
    let y := x.weighted T t h d
    Γ ⊢[PRAAx] frameMinor (y.products Y N h r d) N t h ≐
      frameMinor (x.products Y N h r d) N t h * pw (magnitude (determinant T h)) t := by
  intro r y
  let q := r+h
  let W := blockMetric T t h
  let U := blockDiagMat W (identityMat h) r h
  let V := vcatMat x.constraint x.negPart r h d
  have rows : Γ ⊢[PRAAx] matEq (matMul U V q q d) (vcatMat y.constraint y.negPart r h d) q d :=
    matEq_trans (matMul_blockDiag_vcat _ _ _ _ r h d)
      (matEq_vcatMat (matEq_refl _ r d) (matMul_id_left _ h d))
  have change := matEq_trans (matMul_congr_left Y q d q (matEq_symm rows)) (matMul_assoc U V Y q q d q)
  have mul := rationalEq_trans (determinant_congr_matEq _ _ q change)
    (determinant_matMul U (matMul V Y q d q) q)
  have det := rationalEq_trans (determinant_blockDiag_id_right (Γ := Γ) W r h)
    (determinant_blockMetric T t h)
  have size := rationalEq_trans (abs_congr det)
    (absolute_power t (abs_integer _ (determinant_denominator_one _ _ it)))
  refine Prf.eqTrans ?_ (mul_comm _ _)
  refine natCode_inj (rationalEq_trans (rationalEq_symm (y.frame_measure hn (x.weighted_top it top) bot))
    (rationalEq_trans (abs_congr mul) ?_))
  exact rationalEq_trans (abs_mul _ _) (rationalEq_trans
    (rationalEq_multiply_congr size (x.frame_measure hn top bot)) (rationalEq_of_eq (natCode_multiply _ _)))

#print axioms RationalIntegralBlocks.integer_rect_of_matEq
#print axioms weighted_top
#print axioms weighted_minor

end RationalMetricGraph.Coordinates

end LeanProofs.IPRA.Analysis

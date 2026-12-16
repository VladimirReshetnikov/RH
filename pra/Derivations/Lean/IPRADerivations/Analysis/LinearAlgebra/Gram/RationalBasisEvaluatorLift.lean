import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerStabilizer

/-! # Extending a lift when its projection factors through a field map

The original projection P can be in arbitrary rational lattice
coordinates. Only the map Q restricted to the embedded middle space
needs to be linear over the coefficient algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_assoc matAdd_congr_matEq
  subst_matAdd)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose transpose_congr_matEq)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel
  matSub_congr_matEq matMul_sub_right matMul_sub_left transpose_matAdd transpose_matSub
  metricGram subst_metricGram)
open RationalLiftChainExchange (metricGram_right_factor metricGram_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H A B C D E F J K R S U V X Y b p t : PTm n}
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {M : PTm n}
open RationalBlockTriangular (zeroMat subst_zeroMat matEq_vcatMat matMul_zero_right matMul_zero_left
  matAdd_zero_right)
open RationalMatrixTraceAndProjectors (matSub_zero_right)
open RationalLocalInversion (scaleMat_eq_mul_left)
open RationalMetricPairing (shiftLift subst_shiftLift)
open RationalMetricPairing (GramFamily shift_eq)
open RationalMatrixTraceAndProjectors (matSub_self)

variable {L P Q T N x y s r h u q : PTm n} {W : GramFamily}
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalStarAlgebraTraceForm (isCommRatAlg)
open RationalIntegralBlocks (integerBasis integer_mul)

variable {a v Z : PTm n}

def source (E X b v h : PTm n) :=
  matMul X (evaluator E v h) b (v*h) ((v*h)*h)

def destination (E Y q p h : PTm n) :=
  extend (evaluator E q h) Y (q*h) (q*h) p h

ipra_subst source [subst_matMul,subst_evaluator]
ipra_subst destination [subst_extend,subst_evaluator]

theorem source_integer (basis : Γ ⊢[PRAAx] integerBasis E h)
    (ix : Γ ⊢[PRAAx] integerRect X b (v*h)) :
    Γ ⊢[PRAAx] integerRect (source E X b v h) b ((v*h)*h) :=
  integer_mul ix (evaluator_integer v basis)

theorem factor (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (block : Γ ⊢[PRAAx] isBlockAlgMat E a q v h Z)
    (image : Γ ⊢[PRAAx] matEq (matMul Q X (q*h) b (v*h)) Z (q*h) (v*h))
    (rows : Γ ⊢[PRAAx] matEq (matMul Y P (q*h) p (v*h)) Z (q*h) (v*h)) :
    Γ ⊢[PRAAx] matEq (matMul Q (source E X b v h) (q*h) b ((v*h)*h))
      (extend (destination E Y q p h) P (q*h) p (v*h) h) (q*h) ((v*h)*h) := by
  let L := evaluator E v h
  let K := evaluator E q h
  refine matEq_trans (matEq_symm (matMul_assoc Q X L (q*h) b (v*h) ((v*h)*h)))
    (matEq_trans (matMul_congr_left L (q*h) (v*h) ((v*h)*h) image) ?_)
  exact matEq_trans (evaluator_action alg block)
    (matEq_trans (extend_congr K (q*h) h (matEq_symm rows))
      (matEq_symm (extend_product K Y P (q*h) (q*h) p (v*h) h)))

theorem compatible (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (block : Γ ⊢[PRAAx] isBlockAlgMat E a q v h Z)
    (dim : Γ ⊢[PRAAx] inst1 W.ambient x ≐ v*h)
    (image : Γ ⊢[PRAAx] matEq (matMul Q X (q*h) b (v*h)) Z (q*h) (v*h))
    (rows : Γ ⊢[PRAAx] matEq (matMul Y (W.projection x) (q*h) (inst1 W.width x) (v*h)) Z (q*h) (v*h)) :
    Γ ⊢[PRAAx] intertwines W Q (source E X b v h) (destination E Y q (inst1 W.width x) h) b (q*h) h x := by
  unfold intertwines
  dsimp only
  ipra_rw [dim] using [subst_matEq,subst_matMul,subst_extend]
  exact factor alg block image rows

#print axioms compatible

end LeanProofs.IPRA.Analysis.RationalSplitColumn

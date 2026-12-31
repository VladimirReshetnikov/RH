import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalShortGramBlock
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDoubleCoset
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInducedMetric

/-! # Gram operators in an isometric frame

The equality g A = Y transfers the pullback form of Y to A.
Multiplying by the same inverse source metric gives equal Gram operators. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalGramPullback (metricGram_pullback)
open RationalIndependentColumns (adjoint_gram)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalProjectedEnergy (gramOp blockGram)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem frame_gram_op (G H g Y m : PTm n)
    (hg : Γ ⊢[PRAAx] nonzero (determinant g m))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G g m m) G m m) :
    Γ ⊢[PRAAx] matEq (gramOp G H Y m m) (gramOp G H (frame g Y m) m m) m m := by
  have eq := metricGram_pullback (matEq_symm (mul_frame g Y m hg)) iso
  exact ipra_chain matEq_trans [adjoint_gram G H Y m m,
    matMul_congr_right (ratInv H m) m m m eq,
    matEq_symm (adjoint_gram G H (frame g Y m) m m)]

theorem frame_gram (H g Y U h : PTm n)
    (hg : Γ ⊢[PRAAx] nonzero (determinant g (U*h)))
    (iso : Γ ⊢[PRAAx] matEq (metricGram (blockMetric H U h) g (U*h) (U*h))
      (blockMetric H U h) (U*h) (U*h)) :
    Γ ⊢[PRAAx] matEq (blockGram H Y U h) (blockGram H (frame g Y (U*h)) U h) (U*h) (U*h) :=
  frame_gram_op (blockMetric H U h) (blockMetric H U h) g Y (U*h) hg iso

#print axioms frame_gram_op
#print axioms frame_gram

end LeanProofs.IPRA.Analysis.RationalDoubleCoset

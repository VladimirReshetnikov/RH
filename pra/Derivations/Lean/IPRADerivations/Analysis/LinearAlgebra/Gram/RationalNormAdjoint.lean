import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalConjugatePair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerScalar
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTranspose

/-! # Conjugate norm factors for the repeated trace metric

For a regular action A with CA = BC, the trace pairing identifies B as
its adjoint. The same identity holds on any number of copies. In particular
a scalar norm BA = kI gives a similitude there with multiplier k. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra
open RationalMatrixTranspose (transpose_congr_matEq)
open RationalMetricTraceInequalities (rectMetricAdjoint rectMetricAdjoint_eq_of_pair)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSplitColumn (block_adjoint)
open RationalStarAlgebraTraceForm (algCoords basisTraceGram basisTraceGram_adjoint_regRep
  blockMetric determinant_blockMetric_nonzero isStarAlg isStarAlg_invol_C regRep regRep_algStar)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h A B k : PTm n}

theorem conjugate_adjoint (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (cg : Γ ⊢[PRAAx] conjugatePair E a C h A B) :
    let T := basisTraceGram E C h
    Γ ⊢[PRAAx] matEq (matMul (transpose A h h) T h h h) (matMul T B h h h) h h := by
  intro T
  let x := algCoords A a h
  have rep : Γ ⊢[PRAAx] matEq A (regRep E h x) h h := cg.andE₁
  have bar := ipra_chain matEq_trans [
    regRep_algStar E a C h x star,
    matMul_congr_right C h h h (matMul_congr_left C h h h (matEq_symm rep)),
    matMul_replace_left C h cg.andE₂.andE₂,
    matMul_inverse_pair_right B h (isStarAlg_invol_C star)]
  exact ipra_chain matEq_trans [
    matMul_congr_left T h h h (transpose_congr_matEq rep),
    basisTraceGram_adjoint_regRep E a C h x star,
    matMul_congr_right T h h h bar]

theorem repeat_adjoint (U : PTm n) (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (cg : Γ ⊢[PRAAx] conjugatePair E a C h A B) :
    let G := blockMetric (basisTraceGram E C h) U h
    let m := U*h
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G G (blockMetric A U h) m m) (blockMetric B U h) m m :=
  rectMetricAdjoint_eq_of_pair (determinant_blockMetric_nonzero U nz)
    (matEq_symm (block_adjoint U (conjugate_adjoint star cg)))

theorem repeat_similitude (U : PTm n) (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (ab : Γ ⊢[PRAAx] pair A B h k) (cg : Γ ⊢[PRAAx] conjugatePair E a C h A B) :
    let G := blockMetric (basisTraceGram E C h) U h
    let D := blockMetric A U h
    let m := U*h
    Γ ⊢[PRAAx] factor (rectMetricAdjoint G G D m m) D m k :=
  matEq_trans (matMul_congr_left (blockMetric A U h) (U*h) (U*h) (U*h)
    (repeat_adjoint U star nz cg)) (repeat_pair U ab).andE₂.andE₂.andE₂

#print axioms conjugate_adjoint
#print axioms repeat_adjoint
#print axioms repeat_similitude

end LeanProofs.IPRA.Analysis.RationalNormRows

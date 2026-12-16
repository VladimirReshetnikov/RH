import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarAdjointMap
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewSolution

/-! # Scalar compatibility of the alternating solution -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalStarAlgebraTraceForm (stdCol subst_stdCol blockMetric subst_blockMetric)
variable {K L X Y E u v h j z : PTm n}

open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq transpose_transpose)
variable {C A B T : PTm n}

open RationalSkew (solution adjust)
variable {H F p : PTm n}

theorem respects_adjust
    (inv : Γ ⊢[PRAAx] matEq (matMul C C h h h) (identityMat h) h h)
    (d : Γ ⊢[PRAAx] dualActions H F C p h)
    (a : Γ ⊢[PRAAx] respectsRect H F A p p h)
    (b : Γ ⊢[PRAAx] respectsRect H F B p p h) :
    Γ ⊢[PRAAx] respectsRect H F (adjust A B p) p p h :=
  respectsRect_sub a (respectsRect_add (respectsRect_transpose d (dualActions_reverse inv d) a) b)

theorem respects_solution {P D : PTm n}
    (inv : Γ ⊢[PRAAx] matEq (matMul C C h h h) (identityMat h) h h)
    (d : Γ ⊢[PRAAx] dualActions H F C p h)
    (base : Γ ⊢[PRAAx] respectsRect F F P p p h)
    (rhs : Γ ⊢[PRAAx] respectsRect H F X p p h)
    (adj : Γ ⊢[PRAAx] respectsRect F F A p p h)
    (diag : Γ ⊢[PRAAx] respectsRect F F D p p h) :
    Γ ⊢[PRAAx] respectsRect H F (solution P X A D p p) p p h := by
  have u := respectsRect_mul rhs adj
  have v := respectsRect_mul base adj
  exact respects_adjust inv d (respectsRect_mul (respectsRect_transpose d d diag) u)
    (respectsRect_mul (respectsRect_transpose d d v) u)

#print axioms respects_adjust
#print axioms respects_solution

end LeanProofs.IPRA.Analysis.RationalSplitColumn

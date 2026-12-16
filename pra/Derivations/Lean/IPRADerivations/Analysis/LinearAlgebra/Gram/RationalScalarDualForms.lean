import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarAdjointMap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerSymmetry

/-! # Scalar-compatible forms and pullback along a column map -/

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

variable {G H F I b p : PTm n}

def balanced (I C A b h : PTm n) :=
  respectsRect (adjointTable I C b h) I A b b h

ipra_subst balanced [subst_respectsRect,subst_adjointTable]

theorem balanced_sum_transpose
    (inv : Γ ⊢[PRAAx] matEq (matMul C C h h h) (identityMat h) h h)
    (form : Γ ⊢[PRAAx] balanced I C A b h)
    (sum : Γ ⊢[PRAAx] matEq (matAdd (transpose A b b) A b b) G b b) :
    Γ ⊢[PRAAx] balanced I C G b h := by
  have d := table_dual (Γ := Γ) I C b h
  exact respectsRect_congr (respectsRect_add
    (respectsRect_transpose d (dualActions_reverse inv d) form) form) sum

theorem respects_dual
    (d : Γ ⊢[PRAAx] dualActions H F C p h)
    (form : Γ ⊢[PRAAx] balanced I C G b h)
    (col : Γ ⊢[PRAAx] respectsRect I F X b p h) :
    Γ ⊢[PRAAx] respectsRect H I (dual G X b p) p b h :=
  respectsRect_mul (respectsRect_transpose d (table_dual I C b h) col) form

theorem respects_gram
    (d : Γ ⊢[PRAAx] dualActions H F C p h)
    (form : Γ ⊢[PRAAx] balanced I C G b h)
    (col : Γ ⊢[PRAAx] respectsRect I F X b p h) :
    Γ ⊢[PRAAx] respectsRect H F (metricGram G X b p) p p h :=
  respectsRect_mul (respects_dual d form col) col

#print axioms balanced_sum_transpose
#print axioms respects_dual
#print axioms respects_gram

end LeanProofs.IPRA.Analysis.RationalSplitColumn

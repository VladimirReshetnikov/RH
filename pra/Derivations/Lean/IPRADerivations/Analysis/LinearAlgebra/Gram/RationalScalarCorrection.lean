import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarDualForms
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitActionCentre

/-! # Compatibility of all three blocks from a single column equation -/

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

variable {G H I F p b : PTm n}

theorem correction_of_column
    (inv : Γ ⊢[PRAAx] matEq (matMul C C h h h) (identityMat h) h h)
    (d : Γ ⊢[PRAAx] dualActions H F C p h)
    (form : Γ ⊢[PRAAx] balanced I C A b h)
    (sum : Γ ⊢[PRAAx] matEq (matAdd (transpose A b b) A b b) G b b)
    (col : Γ ⊢[PRAAx] respectsRect I F X b p h) :
    Γ ⊢[PRAAx] correctionAction H I F G A X p b h :=
  .andI (respects_dual d (balanced_sum_transpose inv form sum) col)
    (.andI (respects_gram d form col) col)

#print axioms correction_of_column

end LeanProofs.IPRA.Analysis.RationalSplitColumn

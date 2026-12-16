import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarGridFactor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarGridQuotient
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarAdjugate

/-! # Scalar action on the computed array of residue witnesses -/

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

open RationalStarAlgebraTraceForm (regRep subst_regRep isStarAlg subst_isStarAlg
  algStar subst_algStar basisTraceGram basisTraceGram_adjoint_regRep algStar_invol regRep_congr_matEq)
open RationalKroneckerProduct (matKron_congr_matEq transpose_matKron)
open RationalBlockTriangular (transpose_identityMat)
variable {a N H : PTm n}

open RationalGrid (quotient regularPart regularPart_block quotient_factor)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg)
open RationalCosetCode (Family)
variable {I : Family} {x y : PTm n}

private theorem at_width (y : PTm n)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a (inst1 I.width x))
    (d : Γ ⊢[PRAAx] dualActions H (evaluator E N (inst1 I.width x)) C
      (N*inst1 I.width x) (inst1 I.width x))
    (pair : Γ ⊢[PRAAx] pairsRegular E C L (inst1 I.width x)) :
    let h := inst1 I.width x
    Γ ⊢[PRAAx] respectsRect H (evaluator E N h) (quotient I E L N x y) (N*h) (N*h) h :=
  respectsRect_congr (respectsRect_mul (respects_pairing d pair)
    (evaluator_action alg (regularPart_block I N y alg.andE₁)))
    (matEq_symm (quotient_factor I E L N x y))

theorem respects_quotient (y : PTm n)
    (width : Γ ⊢[PRAAx] inst1 I.width x ≐ h)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (d : Γ ⊢[PRAAx] dualActions H (evaluator E N h) C (N*h) h)
    (pair : Γ ⊢[PRAAx] pairsRegular E C L h) :
    Γ ⊢[PRAAx] respectsRect H (evaluator E N h) (quotient I E L N x y) (N*h) (N*h) h := by
  have all := alg.andI (d.andI pair)
  ipra_rw [width.eqSymm] at all using [subst_evaluator,subst_dualActions,subst_pairsRegular,subst_isCommRatAlg]
  ipra_rw [width.eqSymm] using [subst_respectsRect,subst_evaluator]
  exact at_width y all.andE₁ all.andE₂.andE₁ all.andE₂.andE₂

#print axioms respects_quotient

end LeanProofs.IPRA.Analysis.RationalSplitColumn

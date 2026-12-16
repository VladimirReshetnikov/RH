import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarDualInvolution

/-! # Lift a pairing of regular scalars to the dual of a free module -/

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

def pairsRegular (E C L h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    let z := stdCol (Syn.shift h) (var 0)
    let w := algStar (Syn.shift C) (Syn.shift h) z
    let R := fun v => regRep (Syn.shift E) (Syn.shift h) v
    let b := Syn.shift h
    matEq (matMul (Syn.shift L) (R z) b b b)
      (matMul (transpose (R w) b b) (Syn.shift L) b b b) b b)

ipra_subst pairsRegular [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,subst_regRep,
  subst_algStar,subst_stdCol,subst_transpose]

theorem pairsRegular_at (ok : Γ ⊢[PRAAx] pairsRegular E C L h) (hj : Γ ⊢[PRAAx] lt j h) :
    let z := stdCol h j
    Γ ⊢[PRAAx] matEq (matMul L (regRep E h z) h h h)
      (matMul (transpose (regRep E h (algStar C h z)) h h) L h h h) h h := by
  intro z
  ipra_elim ok at j with [hj] using [pairsRegular,subst_matEq,subst_matMul,subst_regRep,
    subst_algStar,subst_stdCol,subst_transpose]

private theorem trace_pair (z : PTm n) (alg : Γ ⊢[PRAAx] isStarAlg E a C h) :
    let L := basisTraceGram E C h
    Γ ⊢[PRAAx] matEq (matMul L (regRep E h z) h h h)
      (matMul (transpose (regRep E h (algStar C h z)) h h) L h h h) h h :=
  matEq_symm (matEq_trans (basisTraceGram_adjoint_regRep E a C h (algStar C h z) alg)
    (matMul_congr_right _ h h h (regRep_congr_matEq (algStar_invol E a C h z alg))))

theorem trace_pairsRegular (alg : Γ ⊢[PRAAx] isStarAlg E a C h) :
    Γ ⊢[PRAAx] pairsRegular E C (basisTraceGram E C h) h := by
  unfold pairsRegular
  ipra_enter [_hj] with [alg] using [subst_isStarAlg,subst_matEq,subst_matMul,subst_regRep,
    subst_algStar,subst_stdCol,subst_transpose,RationalStarAlgebraTraceForm.subst_basisTraceGram]
  exact trace_pair _ alg

#print axioms trace_pairsRegular

end LeanProofs.IPRA.Analysis.RationalSplitColumn

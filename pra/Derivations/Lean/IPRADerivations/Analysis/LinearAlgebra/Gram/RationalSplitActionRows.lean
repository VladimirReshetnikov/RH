import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitFrameRows

/-! # Three row projections determine a rectangular matrix -/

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

open RationalBlockPartitions (upper lower subst_upper subst_lower top bot)
open RationalBlockTriangular (matEq_vcatMat)
open RationalMatrixTraceAndProjectors (matSub)
variable {K L X Y p b t h : PTm n}

def headOut (p b : PTm n) := upper p (b+p)
def footOut (p b : PTm n) :=
  matMul (lower b p) (lower p (b+p)) p (b+p) (p+(b+p))

ipra_subst headOut [subst_upper]
ipra_subst footOut [subst_matMul,subst_lower]

theorem row_decomposition (Y p b t : PTm n) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] matEq Y (stack (matMul (headOut p b) Y p q t)
      (matMul (midOut p b) Y b q t) (matMul (footOut p b) Y p q t) p b t) q t :=
  matEq_trans (project_rows Y p b t) (matEq_vcatMat (matEq_refl _ p t)
    (matEq_vcatMat (matEq_refl _ b t) (matEq_symm (matMul_assoc _ _ Y p (b+p) (p+(b+p)) t))))

theorem row_ext
    (hd : Γ ⊢[PRAAx] matEq (matMul (headOut p b) X p (p+(b+p)) t)
      (matMul (headOut p b) Y p (p+(b+p)) t) p t)
    (md : Γ ⊢[PRAAx] matEq (matMul (midOut p b) X b (p+(b+p)) t)
      (matMul (midOut p b) Y b (p+(b+p)) t) b t)
    (ft : Γ ⊢[PRAAx] matEq (matMul (footOut p b) X p (p+(b+p)) t)
      (matMul (footOut p b) Y p (p+(b+p)) t) p t) :
    Γ ⊢[PRAAx] matEq X Y (p+(b+p)) t :=
  matEq_trans (row_decomposition X p b t) (matEq_trans (matEq_vcatMat hd (matEq_vcatMat md ft))
    (matEq_symm (row_decomposition Y p b t)))

theorem foot_project (R A J p b t : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (footOut p b) (stack R A J p b t) p (p+(b+p)) t) J p t :=
  matEq_trans (matMul_assoc _ _ _ p (b+p) (p+(b+p)) t)
    (matEq_trans (matMul_congr_right _ p (b+p) t (bot R _ p (b+p) t)) (bot A J b p t))

theorem row_identity (p b : PTm n) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] matEq (identityMat q) (stack (headOut p b) (midOut p b) (footOut p b) p b q) q q := by
  intro q
  exact matEq_trans (row_decomposition _ p b q) (matEq_vcatMat (matMul_id_right _ p q)
    (matEq_vcatMat (matMul_id_right _ b q) (matMul_id_right _ p q)))

#print axioms row_ext
#print axioms foot_project
#print axioms row_identity

end LeanProofs.IPRA.Analysis.RationalSplitColumn

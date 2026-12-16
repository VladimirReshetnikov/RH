import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRectangularAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorScalar

/-! # Test a scalar action on individual vectors and recover it on a basis -/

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

def scalarAt (K u h z : PTm n) :=
  matMul K (inject u h z) u (u*h) u

def respectsAt (K L X u v h z : PTm n) :=
  matEq (matMul X (scalarAt L v h z) u v v)
    (matMul (scalarAt K u h z) X u u v) u v

ipra_subst scalarAt [subst_matMul,subst_inject]
ipra_subst respectsAt [subst_matEq,subst_matMul,subst_scalarAt]

theorem respectsRect_at (z : PTm n) (ok : Γ ⊢[PRAAx] respectsRect K L X u v h) :
    Γ ⊢[PRAAx] respectsAt K L X u v h z :=
  matEq_trans (matEq_symm (matMul_assoc X L _ u v (v*h) v))
    (matEq_trans (matMul_congr_left (inject v h z) u (v*h) v ok)
      (extend_vector K X u u v h z))

def respectsBasis (K L X u v h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    respectsAt (Syn.shift K) (Syn.shift L) (Syn.shift X) (Syn.shift u) (Syn.shift v)
      (Syn.shift h) (stdCol (Syn.shift h) (var 0)))

ipra_subst respectsBasis [Syn.shift_subst,Syn.subst_shift,subst_respectsAt,subst_stdCol]

private theorem on_pick (ok : Γ ⊢[PRAAx] respectsAt K L X u v h (stdCol h j)) :
    Γ ⊢[PRAAx] matEq (matMul (matMul X L u v (v*h)) (pick v h j) u (v*h) v)
      (matMul (extend K X u u v h) (pick v h j) u (v*h) v) u v :=
  matEq_trans (matMul_assoc X L _ u v (v*h) v)
    (matEq_trans ok (matEq_symm (extend_vector K X u u v h (stdCol h j))))

theorem respectsRect_of_basis (ok : Γ ⊢[PRAAx] respectsBasis K L X u v h) :
    Γ ⊢[PRAAx] respectsRect K L X u v h := by
  apply of_picks
  unfold onPicks
  have a := step1_of_all ok
  ipra_enter [_hj] using [subst_matEq,subst_matMul,subst_pick,subst_extend]
  exact on_pick a

#print axioms respectsRect_at
#print axioms respectsRect_of_basis

end LeanProofs.IPRA.Analysis.RationalSplitColumn

import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRectangularAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitActionRows

/-! # Reassemble a scalar-compatible map from its three row blocks -/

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

variable {H I F R A J : PTm n}

def projectedAction (K H I F p b h : PTm n) :=
  let q := p+(b+p)
  respectsRect H K (headOut p b) p q h ⋏
  respectsRect I K (midOut p b) b q h ⋏
  respectsRect F K (footOut p b) p q h

ipra_subst projectedAction [subst_respectsRect,subst_headOut,subst_midOut,subst_footOut]

private theorem projected_respectsRect {P Q Z d q : PTm n}
    (proj : Γ ⊢[PRAAx] respectsRect Q K P d q h)
    (read : Γ ⊢[PRAAx] matEq (matMul P X d q t) Z d t)
    (row : Γ ⊢[PRAAx] respectsRect Q L Z d t h) :
    Γ ⊢[PRAAx] matEq (matMul P (matMul X L q t (t*h)) d q (t*h))
      (matMul P (extend K X q q t h) d q (t*h)) d (t*h) :=
  matEq_trans (matEq_symm (matMul_assoc P X L d q t (t*h)))
    (matEq_trans (respectsRect_congr row (matEq_symm read))
      (matEq_symm (extend_intertwine X t proj)))

theorem respectsRect_stack
    (act : Γ ⊢[PRAAx] projectedAction K H I F p b h)
    (hd : Γ ⊢[PRAAx] respectsRect H L R p t h)
    (md : Γ ⊢[PRAAx] respectsRect I L A b t h)
    (ft : Γ ⊢[PRAAx] respectsRect F L J p t h) :
    Γ ⊢[PRAAx] respectsRect K L (stack R A J p b t) (p+(b+p)) t h :=
  row_ext (projected_respectsRect act.andE₁ (RationalBlockPartitions.top R _ p (b+p) t) hd)
    (projected_respectsRect act.andE₂.andE₁ (mid_project R A J p b t) md)
    (projected_respectsRect act.andE₂.andE₂ (foot_project R A J p b t) ft)

#print axioms respectsRect_stack

end LeanProofs.IPRA.Analysis.RationalSplitColumn

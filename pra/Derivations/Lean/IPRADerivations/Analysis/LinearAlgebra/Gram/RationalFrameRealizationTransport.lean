import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCommonConstraint
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCommonDegree
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCommonTarget

/-! # Obtain the cross-row realization from two independent readings -/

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

open RationalBlockRank (KernelFamily)
open RationalCosetCode (Family)
open RationalMetricPairing (GramFamily)

variable {C : Motion} {W : GramFamily} {P : Padding} {F : KernelFamily}
variable {T : PTm 1} {N x y a c : PTm n}

namespace Motion

theorem realize_other (self : Γ ⊢[PRAAx] C.realizes W N y y)
    (data : Γ ⊢[PRAAx] C.common x y) (basis : Γ ⊢[PRAAx] W.sameInput x y)
    (kernel : Γ ⊢[PRAAx] F.sameInput x y)
    (coord : Γ ⊢[PRAAx] inst1 T y ≐ inst1 T x)
    (dim : Γ ⊢[PRAAx] inst1 C.dimension y ≐ inst1 C.dimension x)
    (l : Γ ⊢[PRAAx] C.read W F (inst1 T x) N x a)
    (r : Γ ⊢[PRAAx] C.read W F (inst1 T y) N y c)
    (px : Γ ⊢[PRAAx] P.checks C F (inst1 T x) N x)
    (py : Γ ⊢[PRAAx] P.checks C F (inst1 T y) N y)
    (low : Γ ⊢[PRAAx] matEq (inst1 C.lower x) (inst1 C.lower y) (N*inst1 F.degree x) N) :
    Γ ⊢[PRAAx] C.realizes W N x y := by
  have con := common_constraint l r kernel coord dim
  refine transport self data basis con.andE₁ dim (Padding.common_degree px py kernel)
    (r.andE₁.eqTrans l.andE₁.eqSymm) con.andE₂ ?_
  ipra_rw [Padding.degree_at px,l.andE₁] using [subst_inst1,subst_matEq]
  exact low

#print axioms realize_other

end Motion
end LeanProofs.IPRA.Analysis.RationalSplitColumn

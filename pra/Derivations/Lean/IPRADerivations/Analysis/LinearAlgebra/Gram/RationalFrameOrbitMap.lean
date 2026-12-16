import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralLevel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerFrame

/-! # Level shears fixing a specified split frame -/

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

/-- The map, its integral increment and its three off-diagonal blocks.
The corner and lower off-diagonal blocks enter the shear with a minus sign. -/
structure OrbitMap (n : ℕ) where
  matrix : PTm n
  step : PTm n
  row : PTm n
  corner : PTm n
  column : PTm n

namespace OrbitMap

variable {G H E M R T p b s C : PTm n}

def allowed (U : OrbitMap n) (G M R T p b s : PTm n) :=
  let q := p+(b+p)
  let Z := stack R T (zeroMat p s) p b s
  special (metric G p b) U.matrix U.step M q ⋏
    matEq (matMul U.matrix Z q q s) Z q s ⋏
    matEq U.matrix (shear U.row U.corner U.column p b) q q

def along (G H E M p b : PTm n) : OrbitMap n :=
  let m := natCode M
  ⟨eichler G H E M p b, increment G H E M p b, scaleMat m (dual G E b p) p b,
    scaleMat m (scaleMat m (metricGram H E b p) p p) p p, scaleMat m E b p⟩

def central (C M p b : PTm n) : OrbitMap n :=
  let m := natCode M
  ⟨centre C M p b, delta (zeroMat p b) C (zeroMat b p) p b,
    scaleMat m (zeroMat p b) p b, scaleMat m C p p, scaleMat m (zeroMat b p) b p⟩

theorem along_allowed (h : Γ ⊢[PRAAx] fixed G H E M R T p b s) :
    Γ ⊢[PRAAx] (along G H E M p b).allowed G M R T p b s :=
  .andI h.andE₁ (.andI h.andE₂ (matEq_refl _ _ _))

theorem central_allowed (h : Γ ⊢[PRAAx] centreFixed G C M R T p b s) :
    Γ ⊢[PRAAx] (central C M p b).allowed G M R T p b s :=
  .andI h.andE₁ (.andI h.andE₂ (matEq_refl _ _ _))

#print axioms along_allowed
#print axioms central_allowed

end OrbitMap
end LeanProofs.IPRA.Analysis.RationalSplitColumn

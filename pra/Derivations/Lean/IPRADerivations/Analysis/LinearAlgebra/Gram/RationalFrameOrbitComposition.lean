import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelComposition
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSpecialComposition
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitShearProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrbitMap

/-! # Composition of frame moves at a fixed level -/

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

namespace OrbitMap

variable {U V : OrbitMap n} {G M R T p b s X Y Z t : PTm n}

def compose (U V : OrbitMap n) (M p b : PTm n) : OrbitMap n :=
  let q := p+(b+p)
  ⟨matMul U.matrix V.matrix q q q, levelProduct U.step V.step M q,
    matAdd U.row V.row p b,
    matAdd (matAdd U.corner V.corner p p) (matMul U.row V.column p b p) p p,
    matAdd U.column V.column b p⟩

theorem compose_allowed (l : Γ ⊢[PRAAx] U.allowed G M R T p b s)
    (r : Γ ⊢[PRAAx] V.allowed G M R T p b s) :
    Γ ⊢[PRAAx] (U.compose V M p b).allowed G M R T p b s := by
  let q := p+(b+p)
  have level := level_product l.andE₁ r.andE₁
  have iso := special_invariants l.andE₁ r.andE₁
  refine .andI (.andI level.andE₁ (.andI level.andE₂ iso))
    (.andI (fixed_product l.andE₂.andE₁ r.andE₂.andE₁) ?_)
  refine matEq_trans (matMul_congr_left V.matrix q q q l.andE₂.andE₂) ?_
  refine matEq_trans (matMul_congr_right _ q q q r.andE₂.andE₂) ?_
  exact shear_product U.row U.corner U.column V.row V.corner V.column p b

theorem compose_action (U V : OrbitMap n) (M p b : PTm n)
    (l : Γ ⊢[PRAAx] matEq (matMul U.matrix Y (p+(b+p)) (p+(b+p)) t) Z (p+(b+p)) t)
    (r : Γ ⊢[PRAAx] matEq (matMul V.matrix X (p+(b+p)) (p+(b+p)) t) Y (p+(b+p)) t) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] matEq (matMul (U.compose V M p b).matrix X q q t) Z q t := by
  intro q
  exact matEq_trans (matMul_assoc U.matrix V.matrix X q q q t)
    (matEq_trans (matMul_congr_right U.matrix q q t r) l)

#print axioms compose_allowed
#print axioms compose_action

end OrbitMap
end LeanProofs.IPRA.Analysis.RationalSplitColumn

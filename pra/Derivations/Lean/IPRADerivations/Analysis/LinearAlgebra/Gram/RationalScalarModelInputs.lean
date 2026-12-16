import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarModel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarLatticeParameters

/-! # Read scalar compatibility from algebra coordinates and trace coefficients -/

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

variable {C : Motion} {W : GramFamily} {P : Padding} {F : KernelFamily} {Z : Closing} {I : Family}
variable {T N x y a c p d : PTm n}

namespace OrbitMap

variable {K : PTm n}

open RationalStarAlgebraTraceForm (isCommRatAlg isRatAlg inRegAlg)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
variable {J : PTm n}

open RationalStarAlgebraTraceForm (isStarAlg)
variable {R : Coordinates n}

/-- The source columns and padding are tested in the surrounding free module.
No action on the split space or on its middle summand is supplied here. -/
def coordinateData (R : Coordinates n) (J : PTm n) (Z : Closing) (C : Motion) (W : GramFamily)
    (P : Padding) (F : KernelFamily) (N x : PTm n) :=
  let h := inst1 F.degree x
  let E := inst1 F.fieldData x
  let a := inst1 F.unit x
  let b := inst1 C.dimension x
  let u := inst1 W.ambient x
  let v := inst1 F.cols x
  let w := R.rank
  isStarAlg E a J h ⋏ regularRetract E a R.embedding R.projection w b h ⋏
    matEq (inst1 C.halfForm x) (R.form E J b h) b b ⋏
    isBlockAlgMat E a w u h (matMul R.embedding (inst1 C.sourceMap x) (w*h) b (u*h)) ⋏
    isBlockAlgMat E a w v h (matMul R.embedding (inst1 P.embedding x) (w*h) b (v*h)) ⋏
    isBlockAlgMat E a N N h (inst1 P.matrix x) ⋏
    matEq (inst1 Z.pairing x) (R.pairing E J h) h h

def coordinateAction (R : Coordinates n) (E J N b h : PTm n) :=
  frameScalars E J (R.action E b h) N b h

theorem scalarData_of_coordinates
    (eq : Γ ⊢[PRAAx] K ≐ coordinateAction R (inst1 F.fieldData x) J N
      (inst1 C.dimension x) (inst1 F.degree x))
    (ok : Γ ⊢[PRAAx] coordinateData R J Z C W P F N x) :
    Γ ⊢[PRAAx] scalarData K J Z C W P F N x := by
  unfold coordinateData at ok
  ipra_rcases ok as ⟨alg,coord,form,src,emb,pad,pair⟩
  apply scalarData_of_middle (B := R.action _ _ _) eq
  exact .andI alg.andE₂.andE₁ (.andI (Coordinates.balanced_form alg coord form)
    (.andI (regular_columns alg.andE₁ coord src) (.andI (regular_columns alg.andE₁ coord emb)
      (.andI pad (Coordinates.regular_pairing alg pair)))))

#print axioms scalarData_of_coordinates

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn

import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarLocalData
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitScalarBlocks

/-! # Derive the ambient scalar checks from the middle module -/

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

variable {B : PTm n}

theorem scalarData_of_middle
    (eq : Γ ⊢[PRAAx] K ≐ frameScalars (inst1 F.fieldData x) J B N
      (inst1 C.dimension x) (inst1 F.degree x))
    (ok : let h := inst1 F.degree x
          let E := inst1 F.fieldData x
          let b := inst1 C.dimension x
          let u := inst1 W.ambient x
          let v := inst1 F.cols x
          Γ ⊢[PRAAx] matEq (matMul J J h h h) (identityMat h) h h ⋏
            balanced B J (inst1 C.halfForm x) b h ⋏
            respectsRect B (evaluator E u h) (inst1 C.sourceMap x) b (u*h) h ⋏
            respectsRect B (evaluator E v h) (inst1 P.embedding x) b (v*h) h ⋏
            isBlockAlgMat E (inst1 F.unit x) N N h (inst1 P.matrix x) ⋏
            pairsRegular E J (inst1 Z.pairing x) h) :
    Γ ⊢[PRAAx] scalarData K J Z C W P F N x := by
  ipra_rcases ok as ⟨inv,bal,src,emb,pad,pair⟩
  have act := projected_of_frame eq
  have mid := matEq_symm (bodyScalar_eq act)
  exact .andI inv (.andI (projected_body act) (.andI (balanced_change bal mid)
    (.andI (respectsRect_change src mid (matEq_refl _ _ _))
      (.andI (respectsRect_change emb mid (matEq_refl _ _ _)) (.andI pad pair)))))

#print axioms scalarData_of_middle

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn

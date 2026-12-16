import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarExtension
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarAdjugate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameAfterMoves

/-! # Scalar compatibility of both computed column corrections -/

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



variable {K : PTm n}

open RationalStarAlgebraTraceForm (isRatAlg)
variable {E h b U : PTm n}

theorem Motion.respects_correction
    (deg : Γ ⊢[PRAAx] inst1 C.degree x ≐ h)
    (src : Γ ⊢[PRAAx] respectsRect K (evaluator E (inst1 W.ambient x) h) (inst1 C.sourceMap x)
      (inst1 C.dimension x) (inst1 W.ambient x*h) h) :
    Γ ⊢[PRAAx] respectsRect K (evaluator E N h) (C.correction W N x a)
      (inst1 C.dimension x) (N*h) h := by
  unfold Motion.correction expanded
  ipra_rw [deg] using [subst_respectsRect,subst_extend]
  exact respects_extend _ _ src

theorem Padding.respects_second
    (alg : Γ ⊢[PRAAx] isRatAlg (inst1 F.fieldData x) U (inst1 F.degree x))
    (emb : Γ ⊢[PRAAx] respectsRect K
      (evaluator (inst1 F.fieldData x) (inst1 F.cols x) (inst1 F.degree x))
      (inst1 P.embedding x) (inst1 C.dimension x) (inst1 F.cols x*inst1 F.degree x) (inst1 F.degree x))
    (adj : Γ ⊢[PRAAx] respectsRect (evaluator (inst1 F.fieldData x) N (inst1 F.degree x))
      (evaluator (inst1 F.fieldData x) N (inst1 F.degree x)) (inst1 P.adjugate x)
      (N*inst1 F.degree x) (N*inst1 F.degree x) (inst1 F.degree x)) :
    Γ ⊢[PRAAx] respectsRect K (evaluator (inst1 F.fieldData x) N (inst1 F.degree x))
      (P.second C F N x c) (inst1 C.dimension x) (N*inst1 F.degree x) (inst1 F.degree x) :=
  respectsRect_mul emb (respectsRect_mul (respects_linear _ _ _ alg) adj)

#print axioms Motion.respects_correction
#print axioms Padding.respects_second

end LeanProofs.IPRA.Analysis.RationalSplitColumn

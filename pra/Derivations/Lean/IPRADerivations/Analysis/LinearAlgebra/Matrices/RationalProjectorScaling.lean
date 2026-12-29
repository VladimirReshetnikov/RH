import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicProjector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerScaling
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger

/-! # Scaling a characteristic projector and its trace together

A polynomial that gives an idempotent on the companion can be
multiplied by any natural number. Its trace on the chosen matrix
then has the corresponding literal natural code. -/

set_option autoImplicit false
set_option maxHeartbeats 1140000
set_option maxRecDepth 22200

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open RationalAlgebra (multiply_congr)
open RationalCharacteristicVariation (coefficients)
open RationalDivision (rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_one scaleMat_congr_matEq)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_scale)
open RationalSignedInteger (natCode natCode_multiply)
open RationalSumLinearity (scaledBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {A m d y r P Q c : PTm n}

theorem scaledProjector.of_scaled (h : Γ ⊢[PRAAx] scaledProjector (natCode one) P m)
    (e : Γ ⊢[PRAAx] matEq Q (scaleMat c P m m) m m) :
    Γ ⊢[PRAAx] scaledProjector c Q m := by
  unfold scaledProjector at h ⊢
  have sq := matEq_trans h (scaleMat_one P m m)
  refine matEq_trans (matEq_matMul e e) (matEq_trans ?_
    (matEq_symm (scaleMat_congr_matEq (rationalEq_refl c) e)))
  ipra_mat_expr [sq]

theorem projectorTest.scale (s : PTm n)
    (h : Γ ⊢[PRAAx] projectorTest F A m d y (natCode one) (natCode r)) :
    Γ ⊢[PRAAx] projectorTest (scaledBody F) A m d (pairT (natCode s) y)
      (natCode s) (natCode (s*r)) := by
  ipra_obtain ⟨hd,sq,tr⟩ := h
  have e (X : PTm n) := scalarHorner_scaled (Γ := Γ) F X m y (natCode s) (le_refl (succ d))
  refine .andI hd (.andI (scaledProjector.of_scaled sq (e _)) ?_)
  exact (matTrace_congr_matEq (e A)).eqTrans ((matTrace_scale _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) tr).eqTrans (natCode_multiply s r)))

#print axioms scaledProjector.of_scaled
#print axioms projectorTest.scale

end LeanProofs.IPRA.Analysis.RationalMatrixHorner

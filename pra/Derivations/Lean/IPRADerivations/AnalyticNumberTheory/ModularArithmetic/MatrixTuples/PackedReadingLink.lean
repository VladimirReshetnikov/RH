import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationScale
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationReading
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalReadingTransfer
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorReading

/-! # Reading the action in local coordinates

The exact change of coordinates passes through rational evaluation.
After clearing the action, the precision cost of the frame is the
exponent of its scaled section. Both exponents precede the row choice. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalEntryExpansion (cleared of_exponent)
open RationalKroneckerProduct (matKron)
open RationalLocalInversion (clearMatExp subst_clearMatExp)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat wellFormedRect_scaleMat)
open RationalMatrixValuation (modAt congrAt reading_transfer)
open RationalSignedInteger (natCode)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation evaluation_scale evaluation_intertwines)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s r E u h L m K A U V W : PTm n}

def readingExponent (p r K m h : PTm n) := clearMatExp p K (m*h) (m*h)+r

ipra_subst readingExponent [subst_clearMatExp]

theorem reading_link (hp : Γ ⊢[PRAAx] prime p)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (act : let Q := matKron U (identityMat h) m m h h
      let d := m*h
      Γ ⊢[PRAAx] matEq (matMul K Q d d d) (matMul Q A d d d) d d)
    (read : Γ ⊢[PRAAx] rationalReading p s m (rationalEvaluation m h u L A) r U V W) :
    let l := readingExponent p r K m h
    Γ ⊢[PRAAx] cleared p l K (m*h) (m*h) ⋏ integralRect p W m m ⋏
      modAt p s (scaledEvaluation p l m h u L K) (scaleMat (natCode (pw p l)) W m m) m m := by
  let c := clearMatExp p K (m*h) (m*h)
  have ik := integral_scaledEvaluation hp row (of_exponent hp (le_refl c))
  have ix := integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (matEq_symm (evaluation_scale m h u L K (natCode (pw p c)))) ik
  ipra_obtain ⟨_,iv,iw,sec,eq⟩ := read
  have link := reading_transfer hp ix iw iv sec (evaluation_intertwines u L act) eq
  exact .andI (of_exponent hp (le_add_right c r)) (.andI iw
    (congrAt hp link (evaluation_scale _ _ _ _ _ _) (matEq_refl _ _ _)))

#print axioms reading_link

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

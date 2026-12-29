import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReadingArrows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorBasisChange

/-! # Comparing two readings of the same field action

A reading already certifies full rank of its basis. When both
changes of coordinates can be cleared by p^a, their evaluations
meet the local comparison conditions in both directions. -/

set_option autoImplicit false
set_option maxHeartbeats 1570000
set_option maxRecDepth 25400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open ColumnFrames.PrimaryFamily (reading_precision)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalEntryExpansion (cleared)
open RationalFullRankSolver (fullColumns)
open RationalMatrixAlgebra (integralRect matMul)
open RationalMatrixValuation (modAt scaled_section_rank)
open RationalMatrixScaling (scalarMat)
open RationalPrimeSplitting (summand inBasis tensorBasisChange tensorBasisChange_inverse
  tensorBasisChange_block tensorBasisChange_intertwines)
open RationalSignedInteger (natCode)
open RationalSlicedFrame (arrowPair responsePrecision)
open RationalSplitColumn (unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a e s l m E u h L A t r U V W j X Y Z : PTm n}

theorem commonReading_section (hp : Γ ⊢[PRAAx] prime p)
    (prec : Γ ⊢[PRAAx] le (responsePrecision l e (a+one)) s)
    (x : Γ ⊢[PRAAx] commonReading p a e s l m E u h L A t r U V W) :
    Γ ⊢[PRAAx] fullColumns U m m ⋏ integralRect p U m m ⋏ integralRect p V m m ⋏
      le (r+one) s ⋏ modAt p s (matMul U V m m m) (scalarMat (natCode (pw p r)) m) m m := by
  dsimp only [commonReading] at x
  ipra_obtain ⟨_,_,_,_,hl,read⟩ := x
  ipra_obtain ⟨iu,iv,_,sec,_⟩ := read
  have lo := reading_precision p r (inBasis A U m h) m h e (le_add_left (Γ := Γ) one a)
  have h := le_trans lo (responsePrecision_le hl prec)
  exact ipra_and [(scaled_section_rank hp h sec).andE₁,iu,iv,h,sec]

theorem commonReading_change (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (responsePrecision l e (a+one)) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (x : Γ ⊢[PRAAx] commonReading p a e s l m E u h L A t r U V W)
    (y : Γ ⊢[PRAAx] commonReading p a e s l m E u h L A t j X Y Z)
    (iS : Γ ⊢[PRAAx] cleared p a (tensorBasisChange U X m h) (m*h) (m*h))
    (it : Γ ⊢[PRAAx] cleared p a (tensorBasisChange X U m h) (m*h) (m*h)) :
    let P := scaledEvaluation p e m h u L (summand (inBasis A U m h) m h t)
    let Q := scaledEvaluation p e m h u L (summand (inBasis A X m h) m h t)
    Γ ⊢[PRAAx] arrowPair p a e (a+one) m P Q W Z
      (scaledEvaluation p a m h u L (tensorBasisChange U X m h))
      (scaledEvaluation p a m h u L (tensorBasisChange X U m h)) := by
  have hu := (commonReading_section hp prec x).andE₁
  have hx := (commonReading_section hp prec y).andE₁
  have inv := tensorBasisChange_inverse h hu hx
  exact commonReading_arrows hp field prec row x y
    (tensorBasisChange_block U X m field.andE₁) (tensorBasisChange_block X U m field.andE₁)
    iS it inv.andE₁ inv.andE₂ (tensorBasisChange_intertwines A h hu hx)

#print axioms commonReading_section
#print axioms commonReading_change

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

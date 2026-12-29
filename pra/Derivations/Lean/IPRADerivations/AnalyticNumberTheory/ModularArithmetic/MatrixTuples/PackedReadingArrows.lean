import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCommonReading

/-! # Comparing two local readings in their own bases

Use one normalized row, a common polynomial and uniform upper
bounds on the costs. Each end may have its own reading exponent,
basis, and integral action. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalEntryExpansion (cleared)
open RationalMatrixAlgebra
open RationalPrimeSplitting (summand inBasis)
open RationalSlicedFrame (responsePrecision precision_loss arrowPair)
open RationalSplitColumn (unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a e s l m E u h L A A' t r U V W j X Y Z S T : PTm n}

theorem commonReading_arrows (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (responsePrecision l e (a+one)) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (x : Γ ⊢[PRAAx] commonReading p a e s l m E u h L A t r U V W)
    (y : Γ ⊢[PRAAx] commonReading p a e s l m E u h L A' t j X Y Z)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h S)
    (inv : Γ ⊢[PRAAx] isBlockAlgMat E u m m h T)
    (iS : Γ ⊢[PRAAx] cleared p a S (m*h) (m*h))
    (it : Γ ⊢[PRAAx] cleared p a T (m*h) (m*h))
    (st : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul S T b b b) (identityMat b) b b)
    (ts : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul T S b b b) (identityMat b) b b)
    (act : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul (inBasis A U m h) S b b b) (matMul S (inBasis A' X m h) b b b) b b) :
    let P := scaledEvaluation p e m h u L (summand (inBasis A U m h) m h t)
    let Q := scaledEvaluation p e m h u L (summand (inBasis A' X m h) m h t)
    Γ ⊢[PRAAx] arrowPair p a e (a+one) m P Q W Z
      (scaledEvaluation p a m h u L S) (scaledEvaluation p a m h u L T) := by
  have hs := le_trans (responsePrecision_pos l e (le_add_left one a)) prec
  ipra_obtain ⟨hk,out,ia,ik,left⟩ := commonReading_data hp field prec row x
  ipra_obtain ⟨hj,out',ip,ij,right⟩ := commonReading_data hp field prec row y
  exact evaluation_arrowPair hp hs field.andE₁ row (le_trans (precision_loss l e (a+one)) prec)
    hk hj out out' mem inv iS it ia ip ik ij st ts act left right

#print axioms commonReading_arrows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

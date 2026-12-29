import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReadingLink
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PowerRemainder
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearedShear

/-! # Reading several local actions at a common clearing exponent

Increasing the clearing exponent multiplies both sides of a local
comparison by the same integral power of p. This preserves the
precision of the row and leaves the integral action unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalEntryExpansion (cleared of_exponent)
open RationalKroneckerProduct (matKron)
open RationalLocalInversion (clearMatExp)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation (modAt congrAt nat_scale_mul nat_scale_congr scaleAt)
open RationalSignedInteger (natCode)
open RationalSlicedFrame (clearPower)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation evaluation_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e l s r E u h L m K A U V W : PTm n}

theorem reading_link_mono (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] le e l)
    (link : Γ ⊢[PRAAx] modAt p s (scaledEvaluation p e m h u L K) (clearPower p e W m) m m) :
    Γ ⊢[PRAAx] modAt p s (scaledEvaluation p l m h u L K) (clearPower p l W m) m m := by
  let d := pw p (monus l e)
  have factor := (mul_comm d (pw p e)).eqTrans (power_factor_of_le p hl).eqSymm
  have rescale (X : PTm n) : Γ ⊢[PRAAx] matEq (scaleMat (natCode d) (clearPower p e X m) m m)
      (clearPower p l X m) m m :=
    matEq_trans (nat_scale_mul _ _ _ _ _) (nat_scale_congr _ _ _ factor)
  have cmp := congrAt hp link (matEq_symm (evaluation_scale m h u L K (natCode (pw p e))))
    (matEq_refl _ _ _)
  exact congrAt hp (scaleAt d hp cmp)
    (matEq_trans (evaluation_scale m h u L K (natCode (pw p l)))
      (matEq_symm (rescale (rationalEvaluation m h u L K)))) (rescale W)

theorem reading_link_common (hp : Γ ⊢[PRAAx] prime p)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (act : let Q := matKron U (identityMat h) m m h h
      let d := m*h
      Γ ⊢[PRAAx] matEq (matMul K Q d d d) (matMul Q A d d d) d d)
    (read : Γ ⊢[PRAAx] rationalReading p s m (rationalEvaluation m h u L A) r U V W)
    (hl : Γ ⊢[PRAAx] le (readingExponent p r K m h) l) :
    Γ ⊢[PRAAx] cleared p l K (m*h) (m*h) ⋏ integralRect p W m m ⋏
      modAt p s (scaledEvaluation p l m h u L K) (clearPower p l W m) m m := by
  have h₀ := reading_link hp row act read
  have low := le_trans (le_add_right (clearMatExp p K (m*h) (m*h)) r) hl
  exact .andI (of_exponent hp low) (.andI h₀.andE₂.andE₁ (reading_link_mono hp hl h₀.andE₂.andE₂))

#print axioms reading_link_mono
#print axioms reading_link_common

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

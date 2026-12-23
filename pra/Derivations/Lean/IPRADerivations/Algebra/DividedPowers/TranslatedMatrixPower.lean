import IPRADerivations.Algebra.DividedPowers.TranslatedCurveProduct
import IPRADerivations.Algebra.FiniteSeries.CommonPower
import IPRADerivations.Algebra.FiniteSeries.CopyConstant
import IPRADerivations.Algebra.FiniteSeries.MatrixRowProgram
import IPRADerivations.Algebra.FiniteSeries.RationalPrefactorPower
import IPRADerivations.Algebra.FiniteSeries.WeightedPrefactor

/-! # Reading translated matrix products with equal multiplicities

At a common multiplicity the residual product consists of a dilated
prefactor and one matrix product raised to that multiplicity. A
rational reading of the matrix product therefore suffices in every
supported degree. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] [ModularCoefficients] {Γ : List (Fm PTm 1)}

theorem translated_matrix_power (p k F R S X d L a h m w M C r : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    let N := wordLength d L
    let W := copyWeights m w (constantWeights m r)
    let l := matrixProgram q F R S d L M
    let Y := curveProgram l p k F R S X d L a h (var 0)
    let B := matrixProduct q F R S d L (w*m) M (curveSeries p k F R S X d a h)
    Γ ⊢[PRAAx] residualProduct Y q F R S p d L C (w*m) W (var 0) ≐
      jetMul q F R S N (wordDilation q F d L p (wordTable d L q F C)) (jetPower q F R S N B r) := by
  intro q N W l Y B
  have rows := curve_program_product l p k F R S X d L a h (w*m) (var 0) hp hq hF hR
    (matrix_linear_forms q F R S d L M (w*m))
  have prod := rows.eqTrans (matrix_program_product q F R S d L (w*m) M _)
  refine jet_mul_congr q F R S N (.eqRefl _) ?_
  exact (weighted_product_constant Y q F R S N (w*m) W (var 0) r hq hF hR
    (copy_constant_weights m w r)).eqTrans (jet_power_congr _ _ _ _ _ prod (.eqRefl _))

theorem translated_matrix_read (p k F R S X d L a h m w M A B r e j : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] coefficients p A (wordBlock d L))
    (hb : Γ ⊢[PRAAx] scaledWords p k F R S X d L B
      (matrixProduct (pw p k) F R S d L (w*m) M (curveSeries p k F R S X d a h)))
    (hr : Γ ⊢[PRAAx] le one r) (hw : Γ ⊢[PRAAx] word d L e j) (hj : Γ ⊢[PRAAx] le j d) :
    let q := pw p k
    let C := integralWordTable p k F R S X d L A
    let W := copyWeights m w (constantWeights m r)
    let Y := curveProgram (matrixProgram q F R S d L M) p k F R S X d L a h (var 0)
    let P := residualProduct Y q F R S p d L C (w*m) W (var 0)
    Γ ⊢[PRAAx] scaledEntry p k F R S X j (wordPowerRead d L (rationalWordTable d L A) B r e j)
      (entry P (wordIndex d L e j)) := by
  intro q C W Y P
  have power := translated_matrix_power p k F R S X d L a h m w M C r hp hq hF hR
  refine scaled_entry_congr (.eqRefl _) (entry_congr power (.eqRefl _)) ?_
  exact integral_word_power_read p k F R S X d L A B _ r e j hp hq hF hR ha hb hr hw hj

#print axioms translated_matrix_power
#print axioms translated_matrix_read

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared

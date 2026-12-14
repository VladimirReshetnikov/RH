import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantValuationRow
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantGramMatrix

/-! Bound the computed valuation row of one fixed Gram matrix.
The integral transform and its two determinant costs may depend on the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Products (fact)
open TerminalOriginalPrimeExponent (SourceData)
open RationalPrimeValuation (nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalDeterminantPrimeIntegral (integralMatrix)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_floor)

variable {Γ : List (Fm PTm 1)}

theorem gram_row_le_stack (z : SourceData) (H B m h r p D V : PTm 1) (k e t g : ZT 1)
    (hp : Γ ⊢[PRAAx] prime p)
    (hH : Γ ⊢[PRAAx] nonzero (determinant H m))
    (hD : Γ ⊢[PRAAx] nonzero (determinant D m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m))
    (hV : Γ ⊢[PRAAx] nonzero (determinant V m))
    (integral : Γ ⊢[PRAAx] integralMatrix p (RationalMatrixProductDeterminant.product
      (RationalMatrixProductDeterminant.product D B m) V m) m)
    (hg : Γ ⊢[PRAAx] zle g (value p (determinant H m)))
    (ht : Γ ⊢[PRAAx] zle (value p (determinant D m)) t)
    (he : Γ ⊢[PRAAx] zle (value p (determinant V m)) (e - ZT.ofNat (h*r)*k)) :
    let Q := determinant (gramMatrix H B m) m
    let Z := z.baseLogDen*z.baseLogDen
    Γ ⊢[PRAAx] zle ((valuationRow z Q h r).val p (var 0))
      (stackFee Z (fact z.far) h r z.lifts (inst2 (principal z) p (var 0))
        (inst2 z.signed.neg p (var 0)) k e t g) :=
  valuation_row_le_stack _ _ _ _ _ _ _ _ _ hp
    (gram_matrix_floor _ _ _ _ _ _ _ _ _ _ hp hH hD hB hV integral hg ht he)

#print axioms gram_row_le_stack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

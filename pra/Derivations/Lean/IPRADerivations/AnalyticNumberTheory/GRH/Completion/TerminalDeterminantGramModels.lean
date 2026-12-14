import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantGramStack
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantValuationModels

/-! Use different integral transforms at each prime to certify the same Gram determinant.
Only the upper fee program U is summed, on the schedule of the exact valuation row. -/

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
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalContext (Uses close)
open TerminalModelGuard (theory maximal)
open TerminalRateAccount (prepend item)

variable {M : PRAModel} {x : M.V}

/-- The metric and completed basis are fixed before the prime is given.
No program for selecting the local changes of basis is required. -/
theorem local_stacks_of_gram (z : SourceData) (H B m h r N : PTm 1) (U : ZB)
    (hH : nonzero (determinant H m) ∈ theory M x)
    (hB : nonzero (determinant B m) ∈ theory M x)
    (rows : ∀ p : PTm 1, lt p N ∈ theory M x → prime p ∈ theory M x →
      ∃ (D V : PTm 1) (k e t g : ZT 1),
        nonzero (determinant D m) ∈ theory M x ∧ nonzero (determinant V m) ∈ theory M x ∧
        integralMatrix p (RationalMatrixProductDeterminant.product
          (RationalMatrixProductDeterminant.product D B m) V m) m ∈ theory M x ∧
        zle g (value p (determinant H m)) ∈ theory M x ∧
        zle (value p (determinant D m)) t ∈ theory M x ∧
        zle (value p (determinant V m)) (e-ZT.ofNat (h*r)*k) ∈ theory M x ∧
        zle (stackFee (z.baseLogDen*z.baseLogDen) (fact z.far) h r z.lifts
          (inst2 (principal z) p (var 0)) (inst2 z.signed.neg p (var 0)) k e t g)
          (U.val p (var 0)) ∈ theory M x) :
    localStacks z (determinant (gramMatrix H B m) m) h r N U (theory M x) := by
  intro p hi hp
  obtain ⟨D,V,k,e,t,g,hD,hV,hI,hg,ht,he,fee⟩ := rows p hi hp
  refine ⟨k,e,t,g,?_,fee⟩
  have nil : Uses (theory M x) [] := by simp [Uses]
  have use := prepend hp (prepend hH (prepend hD (prepend hB (prepend hV
    (prepend hI (prepend hg (prepend ht (prepend he nil))))))))
  exact close (maximal M x) use (gram_matrix_floor p H D B V m g t e (ZT.ofNat (h*r)*k)
    (item use 0) (item use 1) (item use 2) (item use 3) (item use 4)
    (item use 5) (item use 6) (item use 7) (item use 8))

#print axioms local_stacks_of_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

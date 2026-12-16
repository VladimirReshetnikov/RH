import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicSelectedTests
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGreedyClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyImages

/-! # A reduced test for a translated block of cyclic pivots

The reduction only needs to hold on the product of differences.
In particular, the cheaper test Z may depend on the translate. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open RationalGreedySubspaceSelection (greedyBasis greedyRank greedy199Param subst_greedy199Param
  translateBlockBody inst2_translateBlockBody)
open RationalIndependentColumns (selectedBlock selectedRank columnCap subst_columnCap
  imageCaps greedy_cap)
open RationalLocalClearing (clearCost subst_clearCost localBudget greedy_cost)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open RationalIndependentColumns (cap_congr)

theorem translated_test (U : PTm 2) (p G H R Y Z T L m k f a s g y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hsym : Γ ⊢[PRAAx] symmetric H L) (hpiv : Γ ⊢[PRAAx] positivePivots H L)
    (e : Γ ⊢[PRAAx] commuting T k f) (int : Γ ⊢[PRAAx] integralFamily p T k f)
    (iso : Γ ⊢[PRAAx] invariantFamily H Z T L k f)
    (cap : Γ ⊢[PRAAx] columnCap H Z L k a)
    (eq : Γ ⊢[PRAAx] matEq (matMul Z (product T k f) L k k)
      (matMul (matMul R (inst2 U g y) L m m) Y L m k) L k)
    (enough : Γ ⊢[PRAAx] le s (selectedRank G Y m k)) :
    let V := selectedBlock G Y m k s
    let z := greedy199Param G (metricGram G V m s) V m s y
    let W := matMul R (inst2 (translateBlockBody U) g z) L m s
    Γ ⊢[PRAAx] columnCap H W L s (bound a f) ⋏
      le (clearCost p W L s) (clearCost p Z L k) := by
  intro V z W
  have h := selected_test p G H _ Y Z T m L k f a s hp sym piv hsym hpiv e int iso cap eq enough
  have same := matEq_trans (Γ := Γ) (matMul_assoc R (inst2 U g y) V L m m s)
    (matMul_congr_right R L m s (matEq_of_eq (inst2_translateBlockBody U g G (metricGram G V m s) V m s y).eqSymm))
  exact .andI (cap_congr same h.andE₁)
    (le_congr (clearCost_congr_matEq p _ W L s hp same) (.eqRefl _) h.andE₂)

#print axioms translated_test

end LeanProofs.IPRA.Analysis.RationalCyclicAction

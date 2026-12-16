import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyCyclicTests

/-! # Tested bounds for greedy selection directly from the redundant pool

The comparison with a projected operator is only needed for the rank
calculation. Here one tests the original translates, so no denominators
from a section enter the bounds. -/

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
open RationalIndependentColumns (columnCap subst_columnCap
  imageCaps greedy_cap)
open RationalLocalClearing (clearCost subst_clearCost localBudget greedy_cost)
open RationalLocalClearing (cost_integral_right)
open RationalLocalOptimalCarry (clearCost_congr_matEq)

theorem pool_test (U : PTm 2) (G : PTm n) {p H R Y Z T L m k f a b g y : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] symmetric H L) (piv : Γ ⊢[PRAAx] positivePivots H L)
    (e : Γ ⊢[PRAAx] commuting T k f) (int : Γ ⊢[PRAAx] integralFamily p T k f)
    (h : Γ ⊢[PRAAx] reducedAt p H R Y Z T (inst2 U g y) L m k f a b) :
    let z := greedy199Param G zero Y m k y
    let W := matMul R (inst2 (translateBlockBody U) g z) L m k
    Γ ⊢[PRAAx] columnCap H W L k (bound a f) ⋏ le (clearCost p W L k) b := by
  intro z W
  have eq := matEq_trans h.andE₂.andE₂.andE₁ (matEq_trans (matMul_assoc R (inst2 U g y) Y L m m k)
    (matMul_congr_right R L m k (matEq_of_eq (inst2_translateBlockBody U g G zero Y m k y).eqSymm)))
  have cost := cost_integral_right p Z _ L k k hp (product_integral p T k f hp int)
  exact .andI (reduced_cap H Z T L k f a W sym piv e h.andE₁ h.andE₂.andE₁ eq)
    (le_congr (clearCost_congr_matEq p _ W L k hp eq) (.eqRefl _)
      (le_trans cost h.andE₂.andE₂.andE₂))

theorem greedy_pool_tests (U Z : PTm 2) (p G H R Y T L N m k f a b y x j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hsym : Γ ⊢[PRAAx] symmetric H L) (hpiv : Γ ⊢[PRAAx] positivePivots H L)
    (e : Γ ⊢[PRAAx] commuting T k f) (int : Γ ⊢[PRAAx] integralFamily p T k f)
    (hN : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] reducedTests U Z p H R Y T L N m k f a b y x) :
    let z := greedy199Param G zero Y m k y
    let B := greedyBasis (translateBlockBody U) G N m k z j
    let r := greedyRank (translateBlockBody U) G N m k z j
    let W := matMul R B L m r
    Γ ⊢[PRAAx] columnCap H W L r (bound a f) ⋏ le (clearCost p W L r) (j*b) := by
  intro z B r W
  suffices tests : Γ ⊢[PRAAx] imageCaps (translateBlockBody U) H R L N m k z (bound a f) ⋏
      localBudget (translateBlockBody U) p R L N m k z b from
    .andI (greedy_cap _ _ _ _ _ _ _ _ _ _ j sym piv hN tests.andE₁).andE₂
      (greedy_cost _ _ _ _ _ _ _ _ _ _ j hp sym piv hN tests.andE₂).andE₂
  unfold imageCaps localBudget z
  refine .andI ?_ ?_
  all_goals
    ipra_enter [hg] with [hp,hsym,hpiv,e,int,h] using
      [subst_prime,subst_symmetric,subst_positivePivots,subst_commuting,subst_integralFamily,
        subst_reducedTests,subst_inst2,subst_matMul,subst_clearCost,subst_columnCap,
        subst_bound,subst_greedy199Param]
    have both := pool_test U (Syn.shift G) hp hsym hpiv e int (reduced_at h hg)
    first | exact both.andE₁ | exact both.andE₂

#print axioms greedy_pool_tests

end LeanProofs.IPRA.Analysis.RationalCyclicAction

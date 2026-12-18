import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBudgetScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUniformReader

/-! # Each greedy column pays the block allowance once

The total index of the selected lattice can accumulate across steps,
but an entrywise bound does not. Scale the measurement before running
the clearing argument. Each measured incoming block now costs zero. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (full_of_left_inverse)
open RationalGreedySubspaceSelection (greedyBasis greedyRank)
open RationalIndependentColumns (metric_left)
open RationalLocalInversion (scaleMat)
open RationalLocalLattice (width_le)
open RationalMatrixAlgebra
open RationalMatrixValuation (optimalScale integral_optimalScale optimalScale_value)
open RationalPrimeValuation (ratio value_ratio)
open RationalPrimeValuationOrder (zle_congr)
open RationalSymmetricFactorization (symmetric positivePivots)
open Readout (scaleCost)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W : PTm 2} {p R J G L N m k y r b : PTm n}

theorem greedy_allowance (j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] symmetric G m) (hv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N) (hL : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] localBudget W p R L N m k y b) :
    let A := greedyBasis W G N m k y j
    let a := greedyRank W G N m k y j
    Γ ⊢[PRAAx] integralRect p (matMul (scaleMat (ratio p b zero) R L m) A L m a) L a := by
  have rank := greedy_cost _ _ _ _ _ _ _ _ _ _ j hp hs hv hN (localBudget_scale hp hL h)
  have bound := le_congr (.eqRefl _) (mul_zero _) rank.andE₂
  exact integral_of_cost_zero hp (wellFormedRect_matMul _ _ _ _ _) (le_antisymm bound (zero_le _))

theorem greedy_allowance_price (j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] symmetric G m) (hv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] localBudget W p R L N m k y b)
    (inv : Γ ⊢[PRAAx] matEq (matMul J R m L m) (identityMat m) m m)
    (hk : Γ ⊢[PRAAx] le one r) (hr : Γ ⊢[PRAAx] le r (greedyRank W G N m k y j)) :
    Γ ⊢[PRAAx] le r m ⋏ zle (scaleCost p (greedyBasis W G N m k y j) m r)
      (scaleCost p J m L + ZT.ofNat b) := by
  have rank := greedy_cost _ _ _ _ _ _ _ _ _ _ j hp hs hv hN h
  have full := full_of_left_inverse (metric_left _ _ _ _ hs rank.andE₁)
  have cap := le_trans hr (width_le full)
  have hL := le_trans hk (le_trans cap (width_le (full_of_left_inverse inv)))
  have src := greedy_allowance j hp hs hv hN hL h
  have a := value_ratio p b zero hp
  have c := scaled_prefix_le hp inv hk hr full (optimalScale_value _ _ _ hp).andE₁ a.andE₁
    (integral_optimalScale _ _ _ hp) src
  refine .andI cap (zle_congr (ZT.derive rfl) (ZT.derive ?_) c)
  rw [ZT.toZ_add,ZT.toZ_eq a.andE₂,ZT.toZ_add]
  rfl

#print axioms greedy_allowance
#print axioms greedy_allowance_price

end LeanProofs.IPRA.Analysis.RationalLocalClearing

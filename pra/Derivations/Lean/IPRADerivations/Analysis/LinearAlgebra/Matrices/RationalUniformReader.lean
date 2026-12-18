import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyValuation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularFrame

/-! # Uniform prices from the measurement, its reader and the input pool

Only the two fixed rational matrices J and R A enter the upper bounds.
In particular, neither a local row reduction nor the number of greedy
steps occurs in these bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (leftInverse)
open RationalGreedySubspaceSelection (greedy199Param translateBlockBody greedyBasis greedyRank)
open RationalIndependentColumns (selected_factorization)
open RationalIntegerNormalization (positivePart)
open RationalMatrixAlgebra
open RationalMatrixValuation (optimalScale)
open RationalPrimeValuation (value)
open RationalPrimeValuationOrder (zle_add zle_refl zle_trans)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U : PTm 2} {p J R A L m N y k G : PTm n}

theorem RationalProjectedEnergy.Regular.Span.reader_left (e : RationalProjectedEnergy.Regular.Span n) :
    Γ ⊢[PRAAx] matEq (matMul e.reader e.basis e.target e.rows e.target)
      (identityMat e.target) e.target e.target :=
  (selected_factorization _ e.table e.rows e.cols
    (RationalIdentityMetric.sym _) (RationalIdentityMetric.pivots _)).andE₂.andE₂

namespace RationalLocalClearing.Readout

variable {a : Readout n}

def scaleCost (p A m k : PTm n) := value p (optimalScale p A m k)

def poolCost (p R A L m k : PTm n) := positivePart (scaleCost p (matMul R A L m k) L k)

theorem pool_bound (p R A L m k : PTm n) :
    Γ ⊢[PRAAx] zle (scaleCost p (matMul R A L m k) L k) (ZT.ofNat (poolCost p R A L m k)) := by
  let v := scaleCost p (matMul R A L m k) L k
  exact le_congr (add_zero v.pos).eqSymm (add_comm _ _) (Common.le_add_monus v.pos v.neg)

theorem uniform_prices (A k j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] symmetric G m) (hv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] a.checks U p R L m N y)
    (inv : Γ ⊢[PRAAx] matEq (matMul J R m L m) (identityMat m) m m) :
    let x := greedy199Param G zero A m k y
    let W := greedyBasis (translateBlockBody U) G N m k x j
    (Γ ⊢[PRAAx] le one (greedyRank (translateBlockBody U) G N m k x j)) →
    (Γ ⊢[PRAAx] zle (scaleCost p (leftInverse a.F m m) m m) (scaleCost p J m L) ⋏
      zle (scaleCost p W m one) (scaleCost p J m L + ZT.ofNat (poolCost p R A L m k))) := by
  intro x W hr
  have act := (a.measured_translates hp h).andE₂
  have first := greedy_prefix_le (A := A) (k := k) j hp hs hv hN act inv (le_refl one) hr
  exact .andI (inverse_le hp first.andE₁ h inv)
    (zle_trans first.andE₂ (zle_add (zle_refl _) (pool_bound _ _ _ _ _ _)))

theorem integral_prices (j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] symmetric G m) (hv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] a.checks U p R L m N y)
    (inv : Γ ⊢[PRAAx] matEq (matMul J R m L m) (identityMat m) m m)
    (src : Γ ⊢[PRAAx] integralRect p (matMul R A L m k) L k) :
    let x := greedy199Param G zero A m k y
    let W := greedyBasis (translateBlockBody U) G N m k x j
    (Γ ⊢[PRAAx] le one (greedyRank (translateBlockBody U) G N m k x j)) →
    (Γ ⊢[PRAAx] zle (scaleCost p (leftInverse a.F m m) m m) (scaleCost p J m L) ⋏
      zle (scaleCost p W m one) (scaleCost p J m L)) := by
  intro x W hr
  have act := (a.measured_translates hp h).andE₂
  have b := greedy_integral j hp hs hv hN act src
  exact .andI (inverse_le hp (le_trans hr (RationalLocalLattice.width_le b.andE₁)) h inv)
    (RationalMatrixValuation.measured_prefix_le hp inv (le_refl one) hr b.andE₁
      (integral_product_prefix hr b.andE₂))

#print axioms RationalProjectedEnergy.Regular.Span.reader_left
#print axioms uniform_prices
#print axioms integral_prices

end RationalLocalClearing.Readout

end LeanProofs.IPRA.Analysis

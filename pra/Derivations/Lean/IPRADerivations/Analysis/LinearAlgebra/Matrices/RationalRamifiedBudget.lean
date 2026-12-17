import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRamifiedClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScaledClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedTranslates

/-! # The common cost of all translated ramified columns

A weighted translation formula clears the projection after multiplying
it by a scalar. The same scalar is removed from the input only on the
ramified image. A sublattice of bounded index there pays for every
translation of the projected columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (fullColumns leftInverse)
open RationalGreedySubspaceSelection (translateBlockBody greedy199Param)
open RationalLocalClearing (integralTranslates integralWeights weightedSum integral_weighted
  localBudget localBudget_intertwine)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalPrimeValuation (value nonzero subst_value subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U D D' : PTm 2}
    {p T d f H V F K m s β R A L P Z N y z z' G c v : PTm n}

def pricedRestriction (p K s β : PTm n) :=
  integralRect p K s s ⋏ nonzero (determinant K s) ⋏ zle (value p (determinant K s)) (ZT.ofNat β)

ipra_subst pricedRestriction [subst_integralRect,subst_nonzero,subst_determinant,zle,
  subst_value,ZT.subst_ofNat]

def weightedProjection (U : PTm 2) (p P v c m N y : PTm n) :=
  integralWeights p v N ⋏ matEq (scaleMat c P m m) (weightedSum U v m N y) m m

def ramifiedScale (Z T c V m s f : PTm n) :=
  let Δ := product T s f
  matEq (matMul Z Δ m s s) (scaleMat c (matMul V Δ m s s) m s) m s

theorem budget_on_ramified (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] fullColumns F s s) (g : Γ ⊢[PRAAx] integralGauges p F T s f)
    (e : Γ ⊢[PRAAx] commuting T s f) (per : Γ ⊢[PRAAx] periodic T s d f)
    (rank : Γ ⊢[PRAAx] fullColumns H m m)
    (ra : Γ ⊢[PRAAx] matEq R (matMul A H L m m) L m) (ha : Γ ⊢[PRAAx] integralRect p A L m)
    (frame : Γ ⊢[PRAAx] integralTranslates U D p H m m N y z)
    (tr : Γ ⊢[PRAAx] integralTranslates U D' p R L m N y z')
    (proj : Γ ⊢[PRAAx] weightedProjection U p P v c m N y)
    (scale : Γ ⊢[PRAAx] ramifiedScale Z T c V m s f)
    (price : Γ ⊢[PRAAx] pricedRestriction p K s β)
    (test : Γ ⊢[PRAAx] onRamified p H V F K T m s d f) :
    Γ ⊢[PRAAx] localBudget (translateBlockBody U) p R L N m s
      (greedy199Param G zero (matMul (candidates P Z T m s f) (leftInverse F s s) m s s) m s y) β := by
  have int := integral_weighted hp rank frame proj.andE₁ proj.andE₂
  have cost := scaled_projected_cost F hp rank ra ha scale int
  exact localBudget_intertwine hp tr (le_trans cost
    (ramified_cost hp src g e per price.andE₁ price.andE₂.andE₁ price.andE₂.andE₂ test))

#print axioms budget_on_ramified

end LeanProofs.IPRA.Analysis.RationalCyclicAction

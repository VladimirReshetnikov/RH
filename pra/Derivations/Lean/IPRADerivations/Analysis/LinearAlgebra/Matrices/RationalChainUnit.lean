import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainSquares
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramColumnHadamard
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalDividedPowers

/-! # Chain scalars with unit square factors

Constant unit entries give the exact rational code for one in every
initial row and every triangle. No rank or size hypotheses are needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalAlgebra (multiply_congr)
open RationalDividedPowers (one_squared)
open RationalDivision (divide_self subst_divide)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalPrimeValuationOrder (value_one)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalLiftChainExchange

open private triBody inst2_triBody from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

theorem ratProd_ones (m x : PTm n) : Γ ⊢[PRAAx] ratProd scalarOne m x ≐ scalarOne := by
  ipra_induct m using [subst_ratProd,subst_scalarOne]
  · exact ratProd_zero _ _
  · ipra_step [ih] using [subst_ratProd,subst_scalarOne]
    refine (ratProd_succ _ _ _).eqTrans ?_
    simp only [inst2,subst_scalarOne]
    exact (multiply_congr ih (.eqRefl _)).eqTrans one_squared

theorem rowProd_ones (i m x : PTm n) : Γ ⊢[PRAAx] rowProd scalarOne i m x ≐ scalarOne := by
  ipra_induct m using [subst_rowProd,subst_scalarOne]
  · exact rowProd_zero _ _ _
  · ipra_step [ih] using [subst_rowProd,subst_scalarOne]
    refine (rowProd_succ _ _ _ _).eqTrans ?_
    simp only [inst3,subst_scalarOne]
    exact (multiply_congr ih (.eqRefl _)).eqTrans one_squared

private theorem partial_triangle (i m k x : PTm n) :
    Γ ⊢[PRAAx] ratProd (triBody scalarOne) k (pairT i (pairT m x)) ≐ scalarOne := by
  ipra_induct k using [subst_ratProd,subst_scalarOne]
  · exact ratProd_zero _ _
  · ipra_step [ih] using [subst_ratProd,subst_scalarOne]
    refine (ratProd_succ _ _ _).eqTrans ((multiply_congr ih ?_).eqTrans one_squared)
    exact (inst2_triBody _ _ _ _ _).eqTrans (rowProd_ones _ _ _)

theorem triProd_ones (i m x : PTm n) : Γ ⊢[PRAAx] triProd scalarOne i m x ≐ scalarOne :=
  partial_triangle i m m x

end RationalLiftChainExchange

namespace RationalChainVolume

open private scalar_one_power from IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramColumnHadamard
open RationalLiftChainExchange (triProd_ones)

theorem scalar_one (m x : PTm n) : Γ ⊢[PRAAx] scalar scalarOne scalarOne m x ≐ scalarOne := by
  unfold scalar
  ipra_rw [triProd_ones,scalar_one_power] using [subst_divide]
  exact divide_self _ (value_one two prime_two).andE₁

#print axioms RationalLiftChainExchange.ratProd_ones
#print axioms scalar_one

end RationalChainVolume
end LeanProofs.IPRA.Analysis

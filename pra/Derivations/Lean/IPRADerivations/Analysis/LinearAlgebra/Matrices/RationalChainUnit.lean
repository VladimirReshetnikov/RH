import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalProductPadding
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainSquares

/-! # Chain scalars with unit square factors

Constant unit entries give the exact rational code for one in every
initial row and every triangle. No rank or size hypotheses are needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalDivision (divide_self subst_divide rationalEq_of_eq)
open RationalProductLaws (ratProd_one_of_terms)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalPrimeValuation (nonzero_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalLiftChainExchange

open private rowBody triBody inst2_triBody from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

export RationalProductLaws (ratProd_ones)

theorem rowProd_ones (i m x : PTm n) : Γ ⊢[PRAAx] rowProd scalarOne i m x ≐ scalarOne := by
  simpa only [rowProd, rowBody, inst3, subst_scalarOne] using ratProd_ones (Γ := Γ) m (pairT i x)

theorem triProd_ones (i m x : PTm n) : Γ ⊢[PRAAx] triProd scalarOne i m x ≐ scalarOne := by
  refine ratProd_one_of_terms (triBody scalarOne) m (pairT i (pairT m x)) ?_
  ipra_enter [_hi] using [subst_pairT]
  exact rationalEq_of_eq ((inst2_triBody _ _ _ _ _).eqTrans (rowProd_ones _ _ _))

#print axioms rowProd_ones
#print axioms triProd_ones

end RationalLiftChainExchange

namespace RationalChainVolume

open RationalDividedPowers (scalar_one_power)
open RationalLiftChainExchange (triProd_ones)

theorem scalar_one (m x : PTm n) : Γ ⊢[PRAAx] scalar scalarOne scalarOne m x ≐ scalarOne := by
  unfold scalar
  ipra_rw [triProd_ones,scalar_one_power] using [subst_divide]
  exact divide_self _ nonzero_one

#print axioms scalar_one

end RationalChainVolume
end LeanProofs.IPRA.Analysis

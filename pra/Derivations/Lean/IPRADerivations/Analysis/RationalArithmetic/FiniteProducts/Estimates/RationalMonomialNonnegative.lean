import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalMonomialBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalPowerBounds.RationalPowerOrder

/-! # Nonnegative rational monomials with natural exponents -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonomialBound

open_ipra
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalFiniteProduct (product product_zero product_succ subst_product)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalNonnegativeFiniteSums (row_nonnegative subst_nonnegativeRows)
open RationalOrderLaws (positive_nonneg product_nonneg)
open RationalPowerOrder (rational_power_nonneg)
open RationalRepresentationOrder (scalar_one_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monomial_nonnegative (r d : PTm 2) (N x z : PTm n)
    (rows : Γ ⊢[PRAAx] nonnegativeRows r N x) :
    Γ ⊢[PRAAx] rationalLE scalarZero (product (powers r d) N (pairT x z)) := by
  ipra_induct_upto N using [subst_rationalLE,subst_scalarZero,subst_product]
  · exact rationalLE_congr (.eqRefl _) (product_zero _ _).eqSymm (positive_nonneg scalar_one_positive)
  · ipra_step [ih,hi] with [rows] using [subst_rationalLE,subst_scalarZero,subst_product,subst_nonnegativeRows]
    refine rationalLE_congr (.eqRefl _) (product_succ _ _ _).eqSymm (product_nonneg ih ?_)
    exact rationalLE_congr (.eqRefl _) (powers_at _ _ _ _ _).eqSymm
      (rational_power_nonneg (row_nonnegative rows hi) _)

#print axioms monomial_nonnegative

end LeanProofs.IPRA.Analysis.RationalMonomialBound

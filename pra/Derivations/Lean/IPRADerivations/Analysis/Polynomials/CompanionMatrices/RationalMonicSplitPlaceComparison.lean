import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPlaceComparison
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.RationalDiagonalDeterminant

/-!
# Finite-place comparison with a completely split table

A vector of nonzero rational scalars specifies a diagonal table. If the
finite-precision basis comparison succeeds, the original monic norm has
the sum of the signed valuations of those scalars. All exponents are
computed from the original rational entries.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalMonicSplitPlaceComparison

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductFormula (placeFactor)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalPrimeValuation (nonzero value place_factor_of_value inverse_place_factor_of_value)
open RationalMonicScalarNorm (norm)
open RationalMonicPlaceComparison (basisComparisonBit norm_valuation_of_basis_comparison)

export RationalDiagonalMatrix (subst_diagonalEntry diagonal subst_diagonal diagonalProduct subst_diagonalProduct
  nonzeroEntries subst_nonzeroEntries)
export RationalDiagonalDeterminant (diagonal_determinant diagonalValuation subst_diagonalValuation
  diagonal_determinant_valuation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/- Keep the formula used for substitution into split comparisons. -/
private def diagonalLaw (p S m : PTm n) : Fm PTm n :=
  nonzero (diagonalProduct S m) ⋏ ZT.eq (value p (diagonalProduct S m)) (diagonalValuation p S m)
ipra_subst diagonalLaw

theorem diagonal_product_valuation (p S m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] nonzeroEntries S m) : Γ ⊢[PRAAx] diagonalLaw p S m :=
  RationalDiagonalDeterminant.diagonal_product_valuation p S m hp hs

def splitComparisonBit (p F G S E m : PTm n) : PTm n := basisComparisonBit p F G (diagonal S m) E m

theorem split_norm_valuation (p F G S E m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] nonzeroEntries S m) (he : Γ ⊢[PRAAx] nonzero (determinant E m))
    (h : Γ ⊢[PRAAx] splitComparisonBit p F G S E m ≐ one) :
    Γ ⊢[PRAAx] nonzero (norm F G m) ⋏ ZT.eq (value p (norm F G m)) (diagonalValuation p S m) := by
  have d := diagonal_determinant_valuation p S m hp hs
  have c := norm_valuation_of_basis_comparison p F G (diagonal S m) E m hp d.andE₁ he h
  exact .andI c.andE₁ (ZT.derive ((ZT.toZ_eq c.andE₂).trans (ZT.toZ_eq d.andE₂)))

def splitPlaceFactors (p F G S m : PTm n) : Fm PTm n :=
  let q := norm F G m
  let v := diagonalValuation p S m
  (placeFactor p (zabs (numeratorOf q)) (denominatorOf q) ≐ pw p (monus v.pos v.neg)) ⋏
    (placeFactor p (denominatorOf q) (zabs (numeratorOf q)) ≐ pw p (monus v.neg v.pos))

theorem split_norm_place_factors (p F G S E m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] nonzeroEntries S m) (he : Γ ⊢[PRAAx] nonzero (determinant E m))
    (h : Γ ⊢[PRAAx] splitComparisonBit p F G S E m ≐ one) :
    Γ ⊢[PRAAx] splitPlaceFactors p F G S m :=
  let hv := (split_norm_valuation p F G S E m hp hs he h).andE₂
  .andI (place_factor_of_value p _ _ hp hv) (inverse_place_factor_of_value p _ _ hp hv)

theorem actual_split_norm_valuation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (prime (var 0) ⟶ nonzeroEntries (var 3) (var 5) ⟶ nonzero (determinant (var 4) (var 5)) ⟶
      splitComparisonBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) ≐ one ⟶
      nonzero (norm (var 1) (var 2) (var 5)) ⋏
        ZT.eq (value (var 0) (norm (var 1) (var 2) (var 5))) (diagonalValuation (var 0) (var 3) (var 5))) :=
  closeUniv 6 (.impI (.impI (.impI (.impI
    (split_norm_valuation _ _ _ _ _ _ Prf.hyp3 hyp2 Prf.hyp1 Prf.hyp0)))))

theorem actual_split_norm_factors_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (prime (var 0) ⟶ nonzeroEntries (var 3) (var 5) ⟶ nonzero (determinant (var 4) (var 5)) ⟶
      splitComparisonBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) ≐ one ⟶
      splitPlaceFactors (var 0) (var 1) (var 2) (var 3) (var 5)) :=
  closeUniv 6 (.impI (.impI (.impI (.impI
    (split_norm_place_factors _ _ _ _ _ _ Prf.hyp3 hyp2 Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.RationalMonicSplitPlaceComparison

import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianGroupedMoment
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalClearedPair

/-! # Natural weights for the grouped Gaussian moment

Use separate denominator products for real and imaginary matrices.
Each component uses the same diagonal and mixed weights as the
rational pair enumeration. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalClearedSums (pairBound subst_pairBound pair_upper)
open RationalIdentityMetric (sym pivots)
open RationalMatrixFamilies (diagonalBody diagonal_nonnegative error_nonnegative)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y : PTm 2}
  {N s K x y A B : PTm n}

def diagonalWeights (X Y : PTm 2) (N s K x y A B : PTm n) :=
  pairBound (diagonalBody X) (diagonalBody Y) N (diagonalData s K x) (diagonalData s K y) A B

def mixedWeights (X Y : PTm 2) (N s K x y A B : PTm n) :=
  pairBound (mixedTerms X) (mixedTerms Y) N (mixedData s K x) (mixedData s K y) A B

ipra_subst diagonalWeights [subst_pairBound,subst_diagonalData]
ipra_subst mixedWeights [subst_pairBound,subst_mixedData]

theorem diagonal_price (h : Γ ⊢[PRAAx] diagonalWeights X Y N s K x y A B) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode A) (diagonalTotal X Y N s K x y)) (natCode B) :=
  pair_upper (diagonal_nonnegative X N K x (sym s) (pivots s))
    (diagonal_nonnegative Y N K y (sym s) (pivots s)) h

theorem mixed_price (h : Γ ⊢[PRAAx] mixedWeights X Y N s K x y A B) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode A) (mixedTotal X Y N s K x y)) (natCode B) :=
  pair_upper (error_nonnegative _ _ _ _ _ _ _ _) (error_nonnegative _ _ _ _ _ _ _ _) h

#print axioms diagonal_price
#print axioms mixed_price

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

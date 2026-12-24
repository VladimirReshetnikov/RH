import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectorGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUniformHadamard

/-! # Determinant of a perturbed identity on a finite set

If U sends each basis vector to another basis vector, 0 ≤ z ≤ 1/q
gives |det(I − zU)| ≤ (1 + 1/q²)^N. The images may repeat. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalL1 (scalarAbs)
open GaussianRationalPermutationSum (boundedRange subst_boundedRange)
open RationalArgmin (rationalLE transitive subst_rationalLE)
open RationalDeterminantGramMatrix (subst_gramMatrix)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra (subst_identityMat)
open RationalPositiveDefiniteHadamard (gramDiagonalCaps)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm 2} {N x z q : PTm n}

theorem euler_bound (range : Γ ⊢[PRAAx] boundedRange p N x)
    (hq : Γ ⊢[PRAAx] le one q) (hz : Γ ⊢[PRAAx] rationalLE scalarZero z)
    (h : Γ ⊢[PRAAx] rationalLE z (fraction one q)) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (determinant (eulerFactor p N x z) N))
      (fraction (pw (succ (q*q)) N) (pw (q*q) N)) := by
  apply RationalUniformHadamard.absolute (Common.one_le_mul _ _ hq hq) (le_succ_self _)
  unfold gramDiagonalCaps
  ipra_enter [hi] with [range,hq,hz,h] using [subst_boundedRange,subst_fraction,subst_rationalLE,
    subst_scalarZero,subst_gramMatrix,subst_identityMat,subst_eulerFactor,subst_cell]
  exact transitive (euler_diagonal range hz hi) (RationalSquareMajorant.inverse_square_cap hq hz h)

#print axioms euler_bound

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix

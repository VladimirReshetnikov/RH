import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScaledGramOrder
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric

/-! # Hadamard's bound with a common natural cap on diagonal entries -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantOrder

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE subst_rationalLE subst_rationalEq)
open RationalBorderScale (border border_det)
open RationalDivision (rationalEq_of_eq)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalIdentityMetric (sym pivots)
open RationalLiftChainExchange (metricGram_id_basis)
open RationalLocalSmith (isDiagMat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq rationalLE_of_rationalEq_right)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D S D' S' q N : PTm n}

theorem diagLe_congr (hd : Γ ⊢[PRAAx] matEq D D' q q) (hs : Γ ⊢[PRAAx] matEq S S' q q)
    (h : Γ ⊢[PRAAx] diagLe D S q) : Γ ⊢[PRAAx] diagLe D' S' q := by
  unfold diagLe
  ipra_enter [hi] with [hd,hs,h] using [subst_matEq,subst_diagLe,subst_cell,subst_rationalLE]
  exact rationalLE_of_rationalEq (matEq_at hd hi hi) (matEq_at hs hi hi) (diagLe_at h hi)

theorem border_diagonal (N q : PTm n) : Γ ⊢[PRAAx] isDiagMat (border N q) q := by
  apply scale_diagonal
  unfold isDiagMat
  ipra_enter [hi,hj,ne] using [subst_identityMat,subst_cell,subst_rationalEq,subst_scalarZero]
  exact rationalEq_of_eq (identityMat_off _ _ _ hi hj ne)

theorem hadamard_cap (sd : Γ ⊢[PRAAx] symmetric D q) (pd : Γ ⊢[PRAAx] positivePivots D q)
    (diag : Γ ⊢[PRAAx] diagLe D (border N q) q) :
    Γ ⊢[PRAAx] rationalLE (determinant D q) (natCode (pw N q)) := by
  have nz := symmetric_positive_nonzero (identityMat q) q (sym (Γ := Γ) q) (pivots q)
  have eq := metricGram_id_basis (Γ := Γ) (border N q) q
  have cap := diagLe_congr (matEq_symm (metricGram_id_basis D q)) (matEq_symm eq) diag
  exact rationalLE_of_rationalEq_right (border_det N q)
    (determinant_le_of_diagonal_basis sd pd nz eq (border_diagonal N q) cap)

#print axioms hadamard_cap

end LeanProofs.IPRA.Analysis.RationalDeterminantOrder

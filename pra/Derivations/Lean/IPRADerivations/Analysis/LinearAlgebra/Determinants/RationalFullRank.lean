import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantDeficiency
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScalarDeterminantGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalNonzero

/-! # A nonsingular rational matrix has full computed rank after embedding -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFullRank

open_ipra
open GaussianRationalHorner (qzero)
open GaussianRationalRankNullityCriterion (rank)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantDeficiency (full_rank_of_nonzero)
open RationalNonzero (ne_zero_of_nonzero)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix matrix_shape)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem full_of_nonzero (B m : PTm n) (h : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] rank (matrix B m m) m m ≐ m := by
  have neq : Γ ⊢[PRAAx] neg (scalarDet (matrix B m m) m ≐ qzero) :=
    .impI ((ne_zero_of_nonzero _ h).wk.impE ((determinant_embedding B m).wk.eqTrans Prf.hyp0))
  exact full_rank_of_nonzero (matrix B m m) m (matrix_shape B m m) neq

#print axioms full_of_nonzero

end LeanProofs.IPRA.Analysis.RationalFullRank

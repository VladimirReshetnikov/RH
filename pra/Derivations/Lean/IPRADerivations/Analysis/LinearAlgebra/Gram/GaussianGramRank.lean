import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadGramRank
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantDeficiency
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankKernelComparison
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalRootLogDerivative
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds

/-! # Rank of a Gaussian rational Gram matrix

The right kernels of A and A* A agree, even when A has deficient
column rank. A positive lower bound on the Gram determinant hence
gives full column rank of the original rectangular table. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianGramRank

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianRationalLowerBounds (lower norm_positive)
open GaussianRationalRankKernelComparison (sameKernel rank_eq_of_same_kernel)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapComposition (left_map_preserves_null)
open GaussianRationalRootLogDerivative (nonzero_of_norm_positive)
open GaussianRationalRowElimination (shape)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantDeficiency (full_rank_of_nonzero)
open SpreadOrthogonalProjector (gram adjoint subst_gram kernel_inclusion)
open TerminalRowWeightedGram (weighted_gram_shape)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y b m D : PTm n}

theorem gram_kernel (Y b m : PTm n) :
    Γ ⊢[PRAAx] sameKernel (gram Y b m) Y m b m := by
  unfold sameKernel
  ipra_enter using [subst_gram]
  ipra_scope x sh Δ shifting [Y,b,m]
  exact .andI (.impI (kernel_inclusion _ _ _ _ .hyp0))
    (.impI (left_map_preserves_null (adjoint Y' b' m') Y' m' b' m' _ .hyp0))

theorem gram_rank_eq (s : Γ ⊢[PRAAx] shape Y b m) :
    Γ ⊢[PRAAx] rank (gram Y b m) m m ≐ rank Y b m :=
  rank_eq_of_same_kernel _ _ _ _ _ (weighted_gram_shape one Y b m zero) s (gram_kernel _ _ _)

theorem rank_of_lower (s : Γ ⊢[PRAAx] shape Y b m) (hd : Γ ⊢[PRAAx] le one D)
    (d : Γ ⊢[PRAAx] lower (scalarDet (gram Y b m) m) one D) :
    Γ ⊢[PRAAx] rank Y b m ≐ m :=
  (gram_rank_eq s).eqSymm.eqTrans (full_rank_of_nonzero _ _ (weighted_gram_shape one Y b m zero)
    (nonzero_of_norm_positive _ (norm_positive _ _ _ (le_refl _) hd d)))

#print axioms gram_kernel
#print axioms gram_rank_eq
#print axioms rank_of_lower

end LeanProofs.IPRA.Analysis.GaussianGramRank

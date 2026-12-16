import IPRADerivations.Combinatorics.WeightedTests.SpreadRelativeSums
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelTests

/-! # Relative indices and signed vector tests of a positive kernel

If the signed matrix of credits and debits factors entrywise as
a scaled Gram kernel times a dot product, twice the sum of debits
is at most the sum of credits. Only row permutations are used. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.Analysis.RationalNaturalKernel

open_ipra
open RationalSymmetricFactorization (symmetric positivePivots)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueReindex (translations cancel_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem relative_tests {A : ZB3} {K : PTm 3} {F p inv a b : PTm 2}
    {G m D N x y L r u z : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N)
    (perm : Γ ⊢[PRAAx] translations p inv N u)
    (h : Γ ⊢[PRAAx] gram K F G m D N x y)
    (t : Γ ⊢[PRAAx] tests A (LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueReindex.form p a b) K N L y r (pairT u z)) :
    Γ ⊢[PRAAx] le (ap2 (sumF b) N z + ap2 (sumF b) N z) (ap2 (sumF a) N z) := by
  have nonneg := tests_nonnegative gs gp h t
  dsimp only [LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueReindex.form] at nonneg
  exact cancel_rows p inv a b N u z hN perm nonneg

#print axioms relative_tests

end LeanProofs.IPRA.Analysis.RationalNaturalKernel

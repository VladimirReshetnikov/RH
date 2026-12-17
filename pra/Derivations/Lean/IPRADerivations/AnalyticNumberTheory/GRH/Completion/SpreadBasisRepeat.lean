import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisCompression
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRepeatedFrame
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalCertifiedRowRank

/-! A rectangular spanning family remains spanning on any
number of independent classes. Repeat the right inverse along
with the adjoint. No square hypothesis on the family is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalCertifiedRowRank (rank_of_right_inverse)
open GaussianRationalFullRowInverse (inverse_identity)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowIndependence (transpose)
open SpreadNeighborRepeatedColumns (copies dual subst_copies)
open SpreadOrthogonalProjector (adjoint subst_adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (B k s c : PTm n)

def repeatedAdjoint := adjoint (copies (adjoint B k s) s k c) (s*c) (k*c)

ipra_subst repeatedAdjoint [subst_adjoint,subst_copies]

theorem adjoint_span (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] rank (transpose B k s) s k ≐ k) :
    Γ ⊢[PRAAx] rank (transpose (repeatedAdjoint B k s c) (k*c) (s*c)) (s*c) (k*c) ≐ k*c := by
  have inv := inverse_identity _ _ _ ((double_rank B k s).eqTrans h)
  exact rank_of_right_inverse _ _ _ _ (dual c hk inv)

#print axioms adjoint_span

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

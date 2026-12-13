import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisInduced
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalCertifiedRowRank

/-! An orthonormal family of coordinate rows already has the
required rank. Use the same adjoint as in the action estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowElimination (shape)
open GaussianRationalCertifiedRowRank (rank_of_right_inverse)
open SpreadInducedAction (coisometry)
open SpreadOrthogonalProjector (adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rank_of_coisometry (Q v R : PTm n)
    (sq : Γ ⊢[PRAAx] shape Q v R) (h : Γ ⊢[PRAAx] coisometry Q v R) :
    Γ ⊢[PRAAx] rank Q v R ≐ v :=
  full_row_rank Q v R sq (rank_of_right_inverse Q (adjoint Q v R) v R h)

#print axioms rank_of_coisometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

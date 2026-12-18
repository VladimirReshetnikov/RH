import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianCompressionEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpanGaussian

/-! # A Gaussian description of every compression on a regular span

The same column comparison gives the Gram matrix and all the
compressed translations. It passes through the selected basis
and then the shuffle of the two regular copies. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 19500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular.Span

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (permutation)
open GaussianMatrixEnergy
open RationalIdentityMetric (sym pivots)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Span n) {A W s : PTm n}

theorem gaussian_compressions (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p)
    (cols : Γ ⊢[PRAAx] a.reads A W s) :
    let e := a.paired
    Γ ⊢[PRAAx] compressionRows actions (pointAction (permutation true))
      e.metric A W e.target e.N s e.N e.actionCode (pairT e.N e.args) ⋏
      matEq (gramOp e.metric (sourceMetric s) A e.target (s*two))
        (realified (compressed (identityMat e.N) W (identityMat e.N) e.N s) s s) (s*two) (s*two) := by
  intro e
  ipra_rcases e.laws hq hp as ⟨hn,ks,kp,_,_⟩
  let B := matMul e.basis A e.rows e.target (s*two)
  have read := matEq_refl (Γ := Γ) B e.rows (s*two)
  have gram := matEq_refl (Γ := Γ) e.metric e.target e.target
  have gs := sym (Γ := Γ) e.rows
  have gp := pivots (Γ := Γ) e.rows
  have shuffle := double_gram hn
  have comm := interleave_regular a.d a.f hq hp (Common.one_le_two (Γ := Γ))
  refine .andI ?_ ?_
  · refine compressionRows_of_embedding ks kp gram read (e.basis_intertwines hq hp) ?_
    exact compressionRows_of_embedding gs gp shuffle cols comm (repeated_rows _ _ _ _ _ _)
  · refine matEq_trans (matEq_symm (adjoint_pair_of_embedding _ ks kp gram read read)) ?_
    exact matEq_trans (matEq_symm (adjoint_pair_of_embedding _ gs gp shuffle cols cols))
      (repeated_gram _ _ _)

#print axioms gaussian_compressions

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular.Span

import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAbsorbedImages

/-! # Every orthogonal projector contracts column lengths

An orthogonal projector and the metric projector onto its selected
columns fix each other's images. This identifies them and transfers
the column bound without any rank assumption on the projector. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalMatrixAlgebra
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric)
open RationalMetricTraceInequalities (orthProjector)
open RationalOrthogonalBasis (orthProjector_eq_of_mutual_absorb absorbBasis
  absorbCols_kernel_complement positivePivots_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G P W m k a : PTm n}

theorem orthogonal_selected
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) :
    Γ ⊢[PRAAx] matEq P (selectedProjector G P m m) m m := by
  have sel := selected_projector G P m m gs gp
  exact orthProjector_eq_of_mutual_absorb G P _ m gs gp pr sel.andE₁
    (fixes_selected G P P m m gs gp pr.andE₁) sel.andE₂.andE₂

theorem selected_projector_cap (V r : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (cap : Γ ⊢[PRAAx] columnCap G W m k a) :
    Γ ⊢[PRAAx] columnCap G (matMul (selectedProjector G V m r) W m m k) m k a := by
  let B := absorbBasis G zero V m zero r
  let s := selectedRank G V m r
  have piv := (absorbCols_kernel_complement G zero V m zero r gs gp (positivePivots_zero _)).andE₁
  have nz := symmetric_positive_nonzero (metricGram G B m s) s (metricGram_symmetric G B m s gs) piv
  exact projected_cap G B W a m s k gs gp nz cap

theorem orthogonal_cap
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (cap : Γ ⊢[PRAAx] columnCap G W m k a) :
    Γ ⊢[PRAAx] columnCap G (matMul P W m m k) m k a :=
  cap_congr (matMul_congr_left W m m k (matEq_symm (orthogonal_selected gs gp pr)))
    (selected_projector_cap P m gs gp cap)

#print axioms orthogonal_selected
#print axioms orthogonal_cap

end LeanProofs.IPRA.Analysis.RationalIndependentColumns

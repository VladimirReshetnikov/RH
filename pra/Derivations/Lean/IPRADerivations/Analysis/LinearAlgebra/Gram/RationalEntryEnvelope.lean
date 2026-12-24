import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEntryHeight

/-! # A positive entry bound for an arbitrary rational rectangle -/

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMetric (subst_bounded)
open RationalEmbeddedLength (entries column entries_at subst_entries)
open RationalGaussianEmbedding (subst_embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem RationalEmbeddedLength.entries_mono {A m k H K : PTm n}
    (h : Γ ⊢[PRAAx] entries A m k H) (increase : Γ ⊢[PRAAx] le H K) :
    Γ ⊢[PRAAx] entries A m k K := by
  unfold entries column
  ipra_enter [hj,hi] with [h,increase] using [subst_entries,subst_bounded,subst_embed,subst_cell]
  exact bounded_radius_mono_one increase (entries_at h hi hj)

namespace RationalEntryHeight

theorem envelope (A m k : PTm n) :
    Γ ⊢[PRAAx] entries A m k (succ (height A m k)) := by
  refine RationalEmbeddedLength.entries_mono ?_ (le_succ_self _)
  unfold entries column
  ipra_enter [hj,hi] using [subst_height,subst_bounded,subst_embed,subst_cell]
  exact entry _ _ _ hi hj

#print axioms RationalEmbeddedLength.entries_mono
#print axioms envelope

end RationalEntryHeight
end LeanProofs.IPRA.Analysis

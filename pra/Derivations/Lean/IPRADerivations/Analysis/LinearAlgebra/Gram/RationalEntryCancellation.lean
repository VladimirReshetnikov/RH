import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScaling
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedScaling

/-! # Cancelling a common scale and transposing entry bounds -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalEmbeddedLength

open_ipra
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMetric (subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open RationalGaussianEmbedding (embed_congr scale_iff subst_embed)
open RationalMatrixScaling (scaleMat scaleMat_at subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c A m k a : PTm n}

/-- Cancel the same positive integer in the matrix and the entry bound. -/
theorem entries_cancel_unit (hc : Γ ⊢[PRAAx] le one c)
    (b : Γ ⊢[PRAAx] entries (scaleMat (natCode c) A m k) m k c) :
    Γ ⊢[PRAAx] entries A m k one := by
  unfold entries column
  ipra_enter [hj,hi] with [hc,b] using
    [subst_entries,subst_scaleMat,subst_natCode,subst_cell,subst_embed,subst_bounded]
  have scaled := bound_congr (embed_congr (scaleMat_at _ _ _ _ _ _ hi hj))
    (.eqRefl _) (.eqRefl _) (entries_at b hi hj)
  have unit := (scale_iff _ _ hc).iffMpr scaled
  exact bounded_radius_mono _ _ _ one one hc (le_refl one)
    (le_congr (.eqRefl _) (mul_comm _ _) (le_refl _)) unit

theorem entries_transpose (b : Γ ⊢[PRAAx] entries A m k a) :
    Γ ⊢[PRAAx] entries (transpose A m k) k m a := by
  unfold entries column
  ipra_enter [hj,hi] with [b] using [subst_entries,subst_transpose,subst_cell,subst_embed,subst_bounded]
  exact bound_congr (embed_congr (transpose_lookup _ _ _ _ _ hi hj)).eqSymm
    (.eqRefl _) (.eqRefl _) (entries_at b hj hi)

#print axioms entries_cancel_unit
#print axioms entries_transpose

end LeanProofs.IPRA.Analysis.RationalEmbeddedLength

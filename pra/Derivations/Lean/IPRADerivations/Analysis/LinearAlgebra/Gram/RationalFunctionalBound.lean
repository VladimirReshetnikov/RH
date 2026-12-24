import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantFamily
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFunctionalPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionScale
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius

/-! # Entry bounds for a pairing induced by a bounded functional -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open LeanProofs.IPRA.IntOrder (zabs_ofNat)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMetric (subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalActionScale (entries_scale)
open RationalDeterminantFamily (boundedEntries subst_boundedEntries bounded_at)
open RationalEmbeddedLength (entries column subst_entries entries_mul_at)
open RationalGaussianEmbedding (subst_embed embed_congr exact_bound)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode natCode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E d D τ A : PTm n}

theorem form_bound (table : Γ ⊢[PRAAx] boundedEntries E d d D)
    (h : Γ ⊢[PRAAx] entries τ one d A) :
    Γ ⊢[PRAAx] entries (form E d τ) d d (d*(A*D)) := by
  unfold entries column
  ipra_enter [hj,hi] with [table,h] using
    [subst_boundedEntries,subst_entries,subst_form,subst_cell,subst_embed,subst_bounded]
  exact bound_congr (embed_congr (form_cell _ _ hi hj)).eqSymm (.eqRefl _) (.eqRefl _)
    (entries_mul_at h (bounded_at table hi) (le_refl one) hj)

theorem scaled_form_bound (Q : PTm n) (table : Γ ⊢[PRAAx] boundedEntries E d d D)
    (h : Γ ⊢[PRAAx] entries τ one d A) :
    Γ ⊢[PRAAx] entries (scaleMat (natCode Q) (form E d τ) d d) d d (Q*(d*(A*D))) :=
  entries_scale (bound_congr (.eqRefl _) (zabs_ofNat Q) (.eqRefl _)
    (exact_bound (le_refl one) (natCode_represents Q))) (form_bound table h)

#print axioms form_bound
#print axioms scaled_form_bound

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing

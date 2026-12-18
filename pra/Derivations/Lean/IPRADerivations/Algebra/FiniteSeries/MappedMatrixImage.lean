import IPRADerivations.Algebra.FiniteSeries.TowerMatrixBridge
import IPRADerivations.Foundations.SequenceImageArray

/-! # The mapped matrix is an array of images

`TowerMatrixBridge` defines `mappedMatrix φ x r d Λ`, the entrywise image of
an `r × d` coded matrix under `v ↦ inst2 φ v x`. `Foundations/SequenceImageArray`
states the same thing as a relation between two arrays, `arrayImage`, and
constructs an array `imageArray` that satisfies it. The two constructions were
written independently.

* `array_image_mapped_matrix`: the mapped matrix satisfies `arrayImage`.
* `mapped_matrix_image_entry`: the mapped matrix and `imageArray` have the same
  entries for `i < r`, `j < d`.

So a statement that takes an array of images as a hypothesis applies to either
term. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceImageArray (columnImage subst_columnImage arrayImage
  imageArray image_array_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The mapped matrix is an array of images. -/
theorem array_image_mapped_matrix (φ : PTm 2) (Λ x r d : PTm n) :
    Γ ⊢[PRAAx] arrayImage φ Λ (mappedMatrix φ x r d Λ) x r d := by
  unfold arrayImage
  ipra_enter [hj] using [subst_columnImage,subst_mappedMatrix]
  unfold columnImage
  ipra_enter [hi] with [hj] using [subst_entry,subst_inst2,subst_mappedMatrix]
  exact mapped_matrix_at φ _ _ _ _ _ _ hi hj

/-- The mapped matrix and the array of images have the same entries. -/
theorem mapped_matrix_image_entry (φ : PTm 2) {Λ x r d i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry (entry (mappedMatrix φ x r d Λ) i) j ≐
      entry (entry (imageArray φ Λ x r d) i) j :=
  (mapped_matrix_at φ x r d Λ i j hi hj).eqTrans (image_array_entry φ hi hj).eqSymm

#print axioms array_image_mapped_matrix
#print axioms mapped_matrix_image_entry

end LeanProofs.IPRA.Algebra.FiniteSeries

import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.SequenceComposition

/-! # The array of images of a coded array under a term map

A coded array `Λ` has entries `Λ[i][j]`. For a body `f : PTm 2` and a
parameter `x`, the image of an entry `a` is `inst2 f a x`. Statements that
transport a doubly indexed sum along a map need the array of images.

* `columnImage f Λ Λ' x r j`, `arrayImage f Λ Λ' x r d`: the entries of `Λ'`
  are the images of those of `Λ`, in column `j` for the rows `i < r`, and for
  all `i < r`, `j < d`. `column_image_at`, `array_image_column` and
  `array_image_at` read one entry.
* `imageArray f Λ x r d`: the coded array with `r` rows of length `d` whose
  entries are the images. `image_array_entry` reads it and `array_image_map`
  states that it is an array of images, so the relation can always be
  satisfied.

Nothing here refers to a coefficient packet. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Foundations.SequenceImageArray

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence
  sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- In column `j`, the entries of `Λ'` in the rows `i < r` are the images of those of `Λ`. -/
def columnImage (f : PTm 2) (Λ Λ' x r j : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    entry (entry (Syn.shift Λ') (var 0)) (Syn.shift j) ≐
      inst2 f (entry (entry (Syn.shift Λ) (var 0)) (Syn.shift j)) (Syn.shift x))
ipra_subst columnImage [subst_entry,subst_inst2,Syn.subst_shift,Syn.shift_subst]

/-- The entries of `Λ'` are the images of those of `Λ`, for `i < r` and `j < d`. -/
def arrayImage (f : PTm 2) (Λ Λ' x r d : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    columnImage f (Syn.shift Λ) (Syn.shift Λ') (Syn.shift x) (Syn.shift r) (var 0))
ipra_subst arrayImage [subst_columnImage,Syn.subst_shift,Syn.shift_subst]

theorem column_image_at (f : PTm 2) {Λ Λ' x r j i : PTm n}
    (h : Γ ⊢[PRAAx] columnImage f Λ Λ' x r j) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (entry Λ' i) j ≐ inst2 f (entry (entry Λ i) j) x := by
  unfold columnImage at h
  ipra_elim h at i with [hi] using [subst_entry,subst_inst2]

theorem array_image_column (f : PTm 2) {Λ Λ' x r d j : PTm n}
    (h : Γ ⊢[PRAAx] arrayImage f Λ Λ' x r d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] columnImage f Λ Λ' x r j := by
  unfold arrayImage at h
  ipra_elim h at j with [hj] using [subst_columnImage]

theorem array_image_at (f : PTm 2) {Λ Λ' x r d i j : PTm n}
    (h : Γ ⊢[PRAAx] arrayImage f Λ Λ' x r d) (hi : Γ ⊢[PRAAx] lt i r)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry (entry Λ' i) j ≐ inst2 f (entry (entry Λ i) j) x :=
  column_image_at f (array_image_column f h hj) hi

/-- One image: the index is `j` and the data are `pairT i (pairT Λ x)`. -/
def imageArrayCell (f : PTm 2) : PTm 2 :=
  inst2 f (entry (entry (fstT (sndT (var 1))) (fstT (var 1))) (var 0)) (sndT (sndT (var 1)))

/-- One row of images: the index is `i` and the data are `pairT d (pairT Λ x)`. -/
def imageArrayRow (f : PTm 2) : PTm 2 :=
  sequence (imageArrayCell f) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

/-- The array with `r` rows of length `d` whose entries are the images of those of `Λ`. -/
def imageArray (f : PTm 2) (Λ x r d : PTm n) : PTm n :=
  sequence (imageArrayRow f) r (pairT d (pairT Λ x))
ipra_subst imageArray [subst_sequence]

theorem image_array_cell_at (f : PTm 2) (Λ x i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (imageArrayCell f) j (pairT i (pairT Λ x)) ≐
      inst2 f (entry (entry Λ i) j) x := by
  change Γ ⊢[PRAAx] Syn.subst ![j, pairT i (pairT Λ x)] (imageArrayCell f) ≐ _
  simp only [imageArrayCell,subst_inst2,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 f
    (entry_congr (entry_congr ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)) (fst_pair _ _))
      (.eqRefl _))
    ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))

theorem image_array_row_at (f : PTm 2) (Λ x d i : PTm n) :
    Γ ⊢[PRAAx] inst2 (imageArrayRow f) i (pairT d (pairT Λ x)) ≐
      sequence (imageArrayCell f) d (pairT i (pairT Λ x)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT d (pairT Λ x)] (imageArrayRow f) ≐ _
  simp only [imageArrayRow,subst_sequence,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair d (pairT Λ x),snd_pair d (pairT Λ x)] using [subst_sequence]

/-- The entries of the array of images. -/
theorem image_array_entry (f : PTm 2) {Λ x r d i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry (entry (imageArray f Λ x r d) i) j ≐ inst2 f (entry (entry Λ i) j) x := by
  unfold imageArray
  refine (entry_congr ((sequence_decode (imageArrayRow f) hi).eqTrans (image_array_row_at f Λ x d i))
    (.eqRefl j)).eqTrans ?_
  exact (sequence_decode (imageArrayCell f) hj).eqTrans (image_array_cell_at f Λ x i j)

/-- The array of images is an array of images. -/
theorem array_image_map (f : PTm 2) (Λ x r d : PTm n) :
    Γ ⊢[PRAAx] arrayImage f Λ (imageArray f Λ x r d) x r d := by
  unfold arrayImage
  ipra_enter [hj] using [subst_columnImage,subst_imageArray]
  unfold columnImage
  ipra_enter [hi] with [hj] using [subst_entry,subst_inst2,subst_imageArray]
  exact image_array_entry f hi hj

#print axioms array_image_at
#print axioms image_array_entry
#print axioms array_image_map

end LeanProofs.IPRA.Foundations.SequenceImageArray

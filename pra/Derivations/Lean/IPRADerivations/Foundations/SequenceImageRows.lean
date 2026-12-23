import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.SequenceImageCompose

/-! # Reading and composing images of given arrays

Row transport can use any prefix of the available columns. The intermediate
and final arrays in a composite can have their own constructions. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Foundations.SequenceImageArray

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C x y z r d : PTm n}

/-- Read the images in a row, in the orientation used by linear forms. -/
theorem array_image_row (f : PTm 2) {i L : PTm n}
    (image : Γ ⊢[PRAAx] arrayImage f A B x r d)
    (hi : Γ ⊢[PRAAx] lt i r) (hL : Γ ⊢[PRAAx] le L d) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      inst2 f (entry (Syn.shift (entry A i)) (var 0)) (Syn.shift x) ≐
        entry (Syn.shift (entry B i)) (var 0)) := by
  ipra_enter [hj] with [image,hi,hL] using [subst_arrayImage,subst_entry,subst_inst2]
  exact (array_image_at f image hi (lt_of_lt_of_le hj hL)).eqSymm

/-- One row for every bounded index of a maximal consistent theory. -/
theorem array_image_rows_in (f : PTm 2) {Ω : Set (Fm PTm n)} {L : PTm n}
    (max : Maximal MaximalContexts.Consistent Ω)
    (image : arrayImage f A B x r d ∈ Ω) (hL : le L d ∈ Ω) :
    ∀ i : PTm n, lt i r ∈ Ω →
      Fm.all (lt (var 0) (Syn.shift L) ⟶
        inst2 f (entry (Syn.shift (entry A i)) (var 0)) (Syn.shift x) ≐
          entry (Syn.shift (entry B i)) (var 0)) ∈ Ω := by
  intro i hi
  ipra_derive [image,hi,hL] using max
  exact array_image_row f image hi hL

/-- The witnessed images A → B → C give an image A → C. -/
theorem array_image_trans (f g h : PTm 2)
    (comp : Γ ⊢[PRAAx] composedAs f g h x y z)
    (first : Γ ⊢[PRAAx] arrayImage g A B y r d)
    (second : Γ ⊢[PRAAx] arrayImage f B C x r d) :
    Γ ⊢[PRAAx] arrayImage h A C z r d := by
  unfold arrayImage
  ipra_enter [hj] with [comp,first,second] using [subst_composedAs,subst_arrayImage,subst_columnImage]
  unfold columnImage
  ipra_enter [hi] with [comp,first,second,hj] using [subst_composedAs,subst_arrayImage,subst_entry,subst_inst2]
  refine (array_image_at f second hi hj).eqTrans ?_
  exact (congrInst2 f (array_image_at g first hi hj) (.eqRefl _)).eqTrans
    (composed_at f g h _ comp)

#print axioms array_image_row
#print axioms array_image_rows_in
#print axioms array_image_trans

end LeanProofs.IPRA.Foundations.SequenceImageArray

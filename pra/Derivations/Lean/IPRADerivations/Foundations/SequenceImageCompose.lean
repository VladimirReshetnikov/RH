import IPRADerivations.Foundations.SequenceImageArray

/-! # The array of images under a composite

`composedAs f g h x y z` states that `g` followed by `f` agrees with `h` on
every argument: `f (g t y) x = h t z`. Then mapping an array by `g` and the
result by `f` gives an array of images under `h`.

* `composed_at`: one instance of the relation.
* `column_image_compose`, `array_image_compose`: for every array `A`,
  `imageArray f (imageArray g A y r d) x r d` is an array of images of `A`
  under `h`.

The typical use has `g` a section of a quotient map `f`, and `h` the
reduction of a representative: the array of sections followed by the
quotient map is the entrywise reduction of `A`. Nothing here refers to a
coefficient packet. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Foundations.SequenceImageArray

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence
  sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `g` followed by `f` is `h` on every argument. -/
def composedAs (f g h : PTm 2) (x y z : PTm n) : Fm PTm n :=
  Fm.all (inst2 f (inst2 g (var 0) (Syn.shift y)) (Syn.shift x) ≐ inst2 h (var 0) (Syn.shift z))
ipra_subst composedAs [subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem composed_at (f g h : PTm 2) {x y z : PTm n} (t : PTm n)
    (c : Γ ⊢[PRAAx] composedAs f g h x y z) :
    Γ ⊢[PRAAx] inst2 f (inst2 g t y) x ≐ inst2 h t z := by
  unfold composedAs at c
  ipra_elim c at t using [subst_inst2]

theorem column_image_compose (f g h : PTm 2) (A x y z r d j : PTm n)
    (c : Γ ⊢[PRAAx] composedAs f g h x y z) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] columnImage h A (imageArray f (imageArray g A y r d) x r d) z r j := by
  unfold columnImage
  ipra_enter [hi] with [c,hj] using [subst_entry,subst_inst2,subst_imageArray,subst_composedAs]
  refine (image_array_entry f hi hj).eqTrans ?_
  refine (congrInst2 f (image_array_entry g hi hj) (.eqRefl _)).eqTrans ?_
  exact composed_at f g h _ c

/-- Mapping an array by `g` and then by `f` gives an array of images under `h`. -/
theorem array_image_compose (f g h : PTm 2) (A x y z r d : PTm n)
    (c : Γ ⊢[PRAAx] composedAs f g h x y z) :
    Γ ⊢[PRAAx] arrayImage h A (imageArray f (imageArray g A y r d) x r d) z r d := by
  unfold arrayImage
  ipra_enter [hj] with [c] using [subst_columnImage,subst_imageArray,subst_composedAs]
  exact column_image_compose f g h _ _ _ _ _ _ _ c hj

#print axioms composed_at
#print axioms array_image_compose

end LeanProofs.IPRA.Foundations.SequenceImageArray

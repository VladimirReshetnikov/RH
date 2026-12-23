import IPRADerivations.Algebra.FiniteFields.Words.CompanionKernelPair
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesBlocks

/-! # Rectangles of extension-field elements in prime coordinates

Read each entry in base p^f and replace it with the f by f matrix of
multiplication by that element. The stored multiplication matrices act
on rows, so their transposes act on the columns of the new rectangle.
This construction also handles a word with unused leading digits. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid pos)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator (point_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd rem_of_lt)

variable {k : ℕ} {Γ : List (Fm PTm k)}
variable {p f H r s i j u v : PTm k}

private def fieldCell : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  let p := fstT a
  let f := sndT a
  let H := fstT b
  let data := sndT b
  let x := entry (pw p f) (fstT data) (sndT data) (quo (var 1) f) (quo (var 0) f)
  entry p f (multiplicationMatrix p f H x) (rem (var 0) f) (rem (var 1) f)

def fieldRectangle (p f H r s A : PTm k) :=
  pack fieldCell p (f*r) (f*s) (pairT (pairT p f) (pairT H (pairT r A)))

ipra_subst fieldRectangle [subst_pack]

theorem fieldRectangle_lt (r s A : PTm k) (h : Γ ⊢[PRAAx] valid p f H) :
    Γ ⊢[PRAAx] lt (fieldRectangle p f H r s A) (size p (f*r) (f*s)) :=
  pack_lt _ _ _ _ (pos h)

theorem fieldRectangle_at (A : PTm k) (h : Γ ⊢[PRAAx] valid p f H)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s)
    (hu : Γ ⊢[PRAAx] lt u f) (hv : Γ ⊢[PRAAx] lt v f) :
    Γ ⊢[PRAAx] entry p (f*r) (fieldRectangle p f H r s A) (i*f+u) (j*f+v) ≐
      entry p f (multiplicationMatrix p f H (entry (pw p f) r A i j)) v u := by
  have e : Γ ⊢[PRAAx] inst3 fieldCell (j*f+v) (i*f+u) (pairT (pairT p f) (pairT H (pairT r A))) ≐
      entry p f (multiplicationMatrix p f H
        (entry (pw p f) r A (quo (i*f+u) f) (quo (j*f+v) f))) (rem (j*f+v) f) (rem (i*f+u) f) := by
    ipra_eval [fieldCell,subst_entry,subst_multiplicationMatrix,pw,quo,rem]
  have hf := Common.pos_of_one_le h.andE₂.andE₁
  refine (pack_at _ _ (pos h) (block_lt hi hu) (block_lt hj hv)).eqTrans
    ((congrAp2 remF e (.eqRefl _)).eqTrans ?_)
  ipra_rw [pair_fst hf hu,pair_fst hf hv,pair_snd hf hu,pair_snd hf hv]
    using [subst_entry,subst_multiplicationMatrix,rem]
  exact rem_of_lt (Common.pos_of_one_le (pos h)) (entry_lt _ _ _ _ (pos h))

theorem fieldRectangle_block (A : PTm k) (h : Γ ⊢[PRAAx] valid p f H)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] squareBlock p f r s (fieldRectangle p f H r s A) i j ≐
      transpose p f f (multiplicationMatrix p f H (entry (pw p f) r A i j)) := by
  have hp := pos h
  refine ext hp (squareBlock_lt _ _ _ _ _ _ hp) (transpose_lt _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hv,hu] with [hp,h,hi,hj] using [subst_squareBlock,subst_valid,subst_fieldRectangle,
    subst_entry,subst_transpose,subst_multiplicationMatrix]
  exact (squareBlock_entry _ hp hi hj hu hv).eqTrans ((fieldRectangle_at _ h hi hj hu hv).eqTrans
    (transpose_at _ hp hu hv).eqSymm)

theorem scalar_dual_commutes {x : PTm k} (h : Γ ⊢[PRAAx] valid p f H)
    (hx : Γ ⊢[PRAAx] lt x (pw p f)) :
    let C := transpose p f f (companionMatrix p f H)
    let M := transpose p f f (multiplicationMatrix p f H x)
    Γ ⊢[PRAAx] mul p f f f C M ≐ mul p f f f M C :=
  (transpose_mul _ _ _ _ _ (pos h)).eqSymm.eqTrans
    ((transpose_eq _ _ _ (matrix_commutes h hx (point_lt h))).eqTrans
      (transpose_mul _ _ _ _ _ (pos h)))

private theorem fieldBlock_intertwines (A : PTm k) (h : Γ ⊢[PRAAx] valid p f H)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    let B := transpose p f f (companionMatrix p f H)
    let Z := squareBlock p f r s (fieldRectangle p f H r s A) i j
    Γ ⊢[PRAAx] mul p f f f B Z ≐ mul p f f f Z B := by
  have e := fieldRectangle_block A h hi hj
  have comm := scalar_dual_commutes h (entry_lt r A i j (pw_one_le (pos h) f))
  exact (mul_eq p f f f (.eqRefl _) e).eqTrans (comm.eqTrans (mul_eq p f f f e.eqSymm (.eqRefl _)))

theorem fieldRectangle_intertwines (r s A : PTm k) (h : Γ ⊢[PRAAx] valid p f H) :
    let Y := fieldRectangle p f H r s A
    Γ ⊢[PRAAx] mul p (f*r) (f*r) (f*s) (dualBlocks p f H r) Y ≐
      mul p (f*r) (f*s) (f*s) Y (dualBlocks p f H s) := by
  have hp := pos h
  have hf := h.andE₂.andE₁
  have blocks : Γ ⊢[PRAAx] blocksIntertwine p f r s (fieldRectangle p f H r s A)
      (transpose p f f (companionMatrix p f H)) (transpose p f f (companionMatrix p f H)) := by
    unfold blocksIntertwine blocksIntertwineAt
    ipra_enter [hi,hj] with [h] using [subst_valid,subst_squareBlock,subst_fieldRectangle,
      subst_mul,subst_transpose,subst_companionMatrix]
    exact fieldBlock_intertwines _ h hi hj
  have t := fun n => transpose_copies n (companionMatrix p f H) hp hf
  exact (mul_eq _ _ _ _ (t r) (.eqRefl _)).eqTrans ((copies_intertwine hp hf blocks).eqTrans
    (mul_eq _ _ _ _ (.eqRefl _) (t s).eqSymm))

theorem fieldRectangle_images (n h j A : PTm k) (hf : Γ ⊢[PRAAx] valid p f H) :
    Γ ⊢[PRAAx] kernelImagePair p f H (f*(n+h)) (f*n) h (fieldRectangle p f H (n+h) n A)
      (dualBlocks p f H n) (companionBlocks p f H (n+h)) j :=
  standard_kernel_image_pair n h j hf (fieldRectangle_intertwines _ _ _ hf)

#print axioms fieldRectangle_at
#print axioms fieldRectangle_intertwines
#print axioms fieldRectangle_images

end LeanProofs.IPRA.Algebra.FiniteFields

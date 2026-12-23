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
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rmod_congr_arg pmul_comm)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid pos base)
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

theorem fieldRectangle_lt_of_pos (f H r s A : PTm k) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (fieldRectangle p f H r s A) (size p (f*r) (f*s)) :=
  pack_lt _ _ _ _ hp

theorem fieldRectangle_at_of_bounds (H A : PTm k) (hp : Γ ⊢[PRAAx] le one p) (hf : Γ ⊢[PRAAx] le one f)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s)
    (hu : Γ ⊢[PRAAx] lt u f) (hv : Γ ⊢[PRAAx] lt v f) :
    Γ ⊢[PRAAx] entry p (f*r) (fieldRectangle p f H r s A) (i*f+u) (j*f+v) ≐
      entry p f (multiplicationMatrix p f H (entry (pw p f) r A i j)) v u := by
  have e : Γ ⊢[PRAAx] inst3 fieldCell (j*f+v) (i*f+u) (pairT (pairT p f) (pairT H (pairT r A))) ≐
      entry p f (multiplicationMatrix p f H
        (entry (pw p f) r A (quo (i*f+u) f) (quo (j*f+v) f))) (rem (j*f+v) f) (rem (i*f+u) f) := by
    ipra_eval [fieldCell,subst_entry,subst_multiplicationMatrix,pw,quo,rem]
  have live := Common.pos_of_one_le hf
  refine (pack_at _ _ hp (block_lt hi hu) (block_lt hj hv)).eqTrans
    ((congrAp2 remF e (.eqRefl _)).eqTrans ?_)
  ipra_rw [pair_fst live hu,pair_fst live hv,pair_snd live hu,pair_snd live hv]
    using [subst_entry,subst_multiplicationMatrix,rem]
  exact rem_of_lt (Common.pos_of_one_le hp) (entry_lt _ _ _ _ hp)

theorem fieldRectangle_block_of_bounds (H A : PTm k) (hp : Γ ⊢[PRAAx] le one p) (hf : Γ ⊢[PRAAx] le one f)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] squareBlock p f r s (fieldRectangle p f H r s A) i j ≐
      transpose p f f (multiplicationMatrix p f H (entry (pw p f) r A i j)) := by
  refine ext hp (squareBlock_lt _ _ _ _ _ _ hp) (transpose_lt _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hv,hu] with [hp,hf,hi,hj] using [subst_squareBlock,subst_fieldRectangle,
    subst_entry,subst_transpose,subst_multiplicationMatrix]
  exact (squareBlock_entry _ hp hi hj hu hv).eqTrans ((fieldRectangle_at_of_bounds _ _ hp hf hi hj hu hv).eqTrans
    (transpose_at _ hp hu hv).eqSymm)

theorem fieldRectangle_lt (r s A : PTm k) (h : Γ ⊢[PRAAx] valid p f H) :
    Γ ⊢[PRAAx] lt (fieldRectangle p f H r s A) (size p (f*r) (f*s)) :=
  fieldRectangle_lt_of_pos _ _ _ _ _ (pos h)

theorem fieldRectangle_at (A : PTm k) (h : Γ ⊢[PRAAx] valid p f H)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s)
    (hu : Γ ⊢[PRAAx] lt u f) (hv : Γ ⊢[PRAAx] lt v f) :
    Γ ⊢[PRAAx] entry p (f*r) (fieldRectangle p f H r s A) (i*f+u) (j*f+v) ≐
      entry p f (multiplicationMatrix p f H (entry (pw p f) r A i j)) v u :=
  fieldRectangle_at_of_bounds _ _ (pos h) h.andE₂.andE₁ hi hj hu hv

theorem fieldRectangle_block (A : PTm k) (h : Γ ⊢[PRAAx] valid p f H)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] squareBlock p f r s (fieldRectangle p f H r s A) i j ≐
      transpose p f f (multiplicationMatrix p f H (entry (pw p f) r A i j)) :=
  fieldRectangle_block_of_bounds _ _ (pos h) h.andE₂.andE₁ hi hj

/-- Column action by an arbitrary scalar of the monic quotient.
Specializing the scalar to X gives the dual companion blocks. -/
def scalarBlocks (p f H r c : PTm k) :=
  transpose p (f*r) (f*r) (copies p f r (multiplicationMatrix p f H c))

ipra_subst scalarBlocks [subst_transpose,subst_copies,subst_multiplicationMatrix]

theorem matrix_commutes_of_bounds {x c : PTm k} (hp : Γ ⊢[PRAAx] le two p)
    (hH : Γ ⊢[PRAAx] lt H (pw p f)) (hx : Γ ⊢[PRAAx] lt x (pw p f))
    (hc : Γ ⊢[PRAAx] lt c (pw p f)) :
    Γ ⊢[PRAAx] commutes p f (multiplicationMatrix p f H c) (multiplicationMatrix p f H x) := by
  refine (matrix_product_of_bounds hp hH hx hc).eqTrans
    (Prf.eqTrans ?_ (matrix_product_of_bounds hp hH hc hx).eqSymm)
  have e : Γ ⊢[PRAAx] LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.mul p f H x c ≐
      LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.mul p f H c x :=
    rmod_congr_arg (pmul_comm _ _ _ _ (le_trans Common.one_le_two hp))
  ipra_rw [e] using [subst_multiplicationMatrix]

theorem scalar_dual_commutes_of_bounds {x c : PTm k} (hp : Γ ⊢[PRAAx] le two p)
    (hH : Γ ⊢[PRAAx] lt H (pw p f)) (hx : Γ ⊢[PRAAx] lt x (pw p f))
    (hc : Γ ⊢[PRAAx] lt c (pw p f)) :
    let C := transpose p f f (multiplicationMatrix p f H c)
    let M := transpose p f f (multiplicationMatrix p f H x)
    Γ ⊢[PRAAx] mul p f f f C M ≐ mul p f f f M C := by
  have l := le_trans Common.one_le_two hp
  exact (transpose_mul _ _ _ _ _ l).eqSymm.eqTrans
    ((transpose_eq _ _ _ (matrix_commutes_of_bounds hp hH hx hc)).eqTrans
      (transpose_mul _ _ _ _ _ l))

theorem scalar_dual_commutes {x : PTm k} (h : Γ ⊢[PRAAx] valid p f H)
    (hx : Γ ⊢[PRAAx] lt x (pw p f)) :
    let C := transpose p f f (companionMatrix p f H)
    let M := transpose p f f (multiplicationMatrix p f H x)
    Γ ⊢[PRAAx] mul p f f f C M ≐ mul p f f f M C :=
  scalar_dual_commutes_of_bounds (base h) h.andE₂.andE₂.andE₁ hx (point_lt h)

private theorem fieldBlock_intertwines (A : PTm k) {c : PTm k} (hp : Γ ⊢[PRAAx] le two p)
    (hf : Γ ⊢[PRAAx] le one f) (hH : Γ ⊢[PRAAx] lt H (pw p f)) (hc : Γ ⊢[PRAAx] lt c (pw p f))
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    let B := transpose p f f (multiplicationMatrix p f H c)
    let Z := squareBlock p f r s (fieldRectangle p f H r s A) i j
    Γ ⊢[PRAAx] mul p f f f B Z ≐ mul p f f f Z B := by
  have l := le_trans Common.one_le_two hp
  have e := fieldRectangle_block_of_bounds H A l hf hi hj
  have comm := scalar_dual_commutes_of_bounds hp hH (entry_lt r A i j (pw_one_le l f)) hc
  exact (mul_eq p f f f (.eqRefl _) e).eqTrans (comm.eqTrans (mul_eq p f f f e.eqSymm (.eqRefl _)))

theorem fieldRectangle_scalars (r s A : PTm k) {c : PTm k} (hp : Γ ⊢[PRAAx] le two p)
    (hf : Γ ⊢[PRAAx] le one f) (hH : Γ ⊢[PRAAx] lt H (pw p f)) (hc : Γ ⊢[PRAAx] lt c (pw p f)) :
    let Y := fieldRectangle p f H r s A
    Γ ⊢[PRAAx] mul p (f*r) (f*r) (f*s) (scalarBlocks p f H r c) Y ≐
      mul p (f*r) (f*s) (f*s) Y (scalarBlocks p f H s c) := by
  have l := le_trans Common.one_le_two hp
  let C := multiplicationMatrix p f H c
  have blocks : Γ ⊢[PRAAx] blocksIntertwine p f r s (fieldRectangle p f H r s A)
      (transpose p f f C) (transpose p f f C) := by
    unfold C blocksIntertwine blocksIntertwineAt
    ipra_enter [hi,hj] with [hp,hf,hH,hc] using [subst_squareBlock,subst_fieldRectangle,
      subst_mul,subst_transpose,subst_multiplicationMatrix]
    exact fieldBlock_intertwines _ hp hf hH hc hi hj
  have t := fun n => transpose_copies n C l hf
  exact (mul_eq _ _ _ _ (t r) (.eqRefl _)).eqTrans ((copies_intertwine l hf blocks).eqTrans
    (mul_eq _ _ _ _ (.eqRefl _) (t s).eqSymm))

theorem fieldRectangle_intertwines (r s A : PTm k) (h : Γ ⊢[PRAAx] valid p f H) :
    let Y := fieldRectangle p f H r s A
    Γ ⊢[PRAAx] mul p (f*r) (f*r) (f*s) (dualBlocks p f H r) Y ≐
      mul p (f*r) (f*s) (f*s) Y (dualBlocks p f H s) :=
  fieldRectangle_scalars _ _ _ (base h) h.andE₂.andE₁ h.andE₂.andE₂.andE₁ (point_lt h)

theorem fieldRectangle_images (n h j A : PTm k) (hf : Γ ⊢[PRAAx] valid p f H) :
    Γ ⊢[PRAAx] kernelImagePair p f H (f*(n+h)) (f*n) h (fieldRectangle p f H (n+h) n A)
      (dualBlocks p f H n) (companionBlocks p f H (n+h)) j :=
  standard_kernel_image_pair n h j hf (fieldRectangle_intertwines _ _ _ hf)

#print axioms fieldRectangle_at_of_bounds
#print axioms fieldRectangle_block_of_bounds
#print axioms fieldRectangle_at
#print axioms matrix_commutes_of_bounds
#print axioms fieldRectangle_scalars
#print axioms fieldRectangle_intertwines
#print axioms fieldRectangle_images

end LeanProofs.IPRA.Algebra.FiniteFields

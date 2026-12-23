import IPRADerivations.Algebra.FiniteFields.Words.FieldImageCounts

/-! # Integral triangular transfer on the image counts of a field rectangle

The sum evaluates the target counts directly at a packed rectangle.
For every valid field of square size and every row covered by μ, the
integer result is p^μ times the corresponding source count. All entries
have the same total degree i in the omitted scalar character. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base subst_valid)
open LeanProofs.IPRA.Combinatorics.GaussianBinomial
  (integralEntry subst_integralEntry appliesRow integral_table)
open LeanProofs.IPRA.Combinatorics.GaussianBinomialScaling (rowExponent rowExponent_le)

variable {k : ℕ} {Γ : List (Fm PTm k)}
variable {p f H z n h A μ b T B r i : PTm k}

def imageTerm (p f H z n h A μ b T i j : PTm k) :=
  integralEntry p (pw p f) μ b T n h i j * ZT.ofNat (targetImages p f H z n h A j)

def imageArgs (p f H z n h A μ b T i : PTm k) :=
  pairT (pairT (pairT p f) (pairT H z)) (pairT (pairT (pairT n h) (pairT A μ)) (pairT (pairT b T) i))

private def imageAt (j t : PTm k) :=
  let u := fstT t
  let v := fstT (sndT t)
  let w := sndT (sndT t)
  imageTerm (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT (fstT v)) (sndT (fstT v)) (fstT (sndT v)) (sndT (sndT v))
    (fstT (fstT w)) (sndT (fstT w)) (sndT w) j

def imageBody : ZB :=
  let e := imageAt (var 0) (var 1)
  ⟨e.pos,e.neg⟩

def imageSum (p f H z n h A μ b T i : PTm k) :=
  imageBody.sum (succ i) (imageArgs p f H z n h A μ b T i)

ipra_subst imageTerm [ZT.subst_mul,subst_integralEntry,ZT.subst_ofNat,subst_targetImages]
ipra_subst imageArgs
ipra_subst imageAt [subst_imageTerm]
ipra_subst imageSum [ZB.subst_sum,subst_imageArgs]

theorem imageBody_at (p f H z n h A μ b T i j : PTm k) :
    Γ ⊢[PRAAx] ZT.eq (imageBody.val j (imageArgs p f H z n h A μ b T i))
      (imageTerm p f H z n h A μ b T i j) := by
  change Γ ⊢[PRAAx] ZT.eq ((imageAt (var 0) (var 1)).subst
    ![j,imageArgs p f H z n h A μ b T i]) _
  simp only [subst_imageAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold imageAt imageArgs
  unfold ZT.eq
  dsimp only
  ipra_pair_simp using [subst_imageTerm]

theorem imageRow (z n h A μ b T i : PTm k) (hf : Γ ⊢[PRAAx] valid p f H) :
    Γ ⊢[PRAAx] appliesRow imageBody (imageArgs p f H z n h A μ b T i)
      p (pw p f) z μ b T n (fieldNullity p f H n h A + h) h i := by
  unfold appliesRow
  ipra_enter [_hj] with [hf] using [subst_valid,subst_imageArgs,subst_fieldNullity]
  apply ZT.derive
  rw [ZT.toZ_eq (imageBody_at _ _ _ _ _ _ _ _ _ _ _ _)]
  unfold imageTerm
  rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_ofNat,natEq (target_count _ _ _ _ _ hf)]

theorem image_transfer (n A : PTm k) (hf : Γ ⊢[PRAAx] valid p f H)
    (hz : Γ ⊢[PRAAx] z ≐ pw p b) (hq : Γ ⊢[PRAAx] pw p f ≐ z*z)
    (hh : Γ ⊢[PRAAx] h ≐ succ T) (cover : Γ ⊢[PRAAx] le (rowExponent b T i) μ) :
    Γ ⊢[PRAAx] ZT.eq (imageSum p f H z n h A μ b T i)
      (ZT.ofNat (pw p μ * sourceImages p f H z n h A i)) := by
  ipra_rw [source_count z n h A i hf] using [ZT.subst_eq,ZT.subst_ofNat]
  exact integral_table hz hq (le_trans (base hf) (le_base_pw hf.andE₂.andE₁)) hh
    (le_add_left _ _) cover (imageRow _ _ _ _ _ _ _ _ hf)

theorem image_transfer_box (n A : PTm k) (hf : Γ ⊢[PRAAx] valid p f H)
    (hz : Γ ⊢[PRAAx] z ≐ pw p b) (hq : Γ ⊢[PRAAx] pw p f ≐ z*z)
    (hh : Γ ⊢[PRAAx] h ≐ succ T) (hi : Γ ⊢[PRAAx] le i r)
    (hr : Γ ⊢[PRAAx] le r T) (hb : Γ ⊢[PRAAx] le (two*b) B) :
    Γ ⊢[PRAAx] ZT.eq (imageSum p f H z n h A (B*r*T) b T i)
      (ZT.ofNat (pw p (B*r*T) * sourceImages p f H z n h A i)) :=
  image_transfer n A hf hz hq hh (rowExponent_le hi hr hb)

#print axioms imageBody_at
#print axioms image_transfer
#print axioms image_transfer_box

end LeanProofs.IPRA.Algebra.FiniteFields

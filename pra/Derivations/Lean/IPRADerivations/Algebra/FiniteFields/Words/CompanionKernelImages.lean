import IPRADerivations.Algebra.FiniteFields.Words.CompanionKernelDimension
import IPRADerivations.Algebra.FiniteFields.Words.CompanionImageCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedNullityTranspose

/-! # Images in the two kernels of a rectangular intertwiner

All matrix operations use the prime radix p. In the two kernels the induced
actions determine extension dimensions. Their difference is the excess
number of rows divided by the field degree. Counting distinct frame images
then gives both Gaussian coefficients, including the vanishing cases.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (prime_of_test)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open LeanProofs.IPRA.Combinatorics.GaussianBinomial (qBinom subst_qBinom)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p f H m l h Y U W : PTm n}

/-- Count the distinct images of j-block companion frames in kernel coordinates. -/
def kernelImages (p f H m l Y U j : PTm n) :=
  FrameImages.count p (nullity p m l Y) f j (kernelAction p m l Y U) (companionMatrix p f H)

ipra_subst kernelImages [FrameImages.subst_count,subst_nullity,subst_kernelAction,subst_companionMatrix]

theorem kernel_images (m l Y U j : PTm n) (hf : Γ ⊢[PRAAx] valid p f H) :
    Γ ⊢[PRAAx] kernelImages p f H m l Y U j ≐
      qBinom (pw p f) (kernelDimension p f H m l Y U) j :=
  image_count_dimension (nullity p m l Y) j (kernelAction p m l Y U) hf

theorem kernel_dimension_transpose (hf : Γ ⊢[PRAAx] valid p f H)
    (hm : Γ ⊢[PRAAx] m ≐ l + f*h)
    (e : Γ ⊢[PRAAx] mul p m m l W Y ≐ mul p m l l Y U)
    (full : Γ ⊢[PRAAx] homCount p l f U (companionMatrix p f H) ≐ pw p l)
    (dual : Γ ⊢[PRAAx] homCount p m f (transpose p m m W) (companionMatrix p f H) ≐ pw p m) :
    Γ ⊢[PRAAx] kernelDimension p f H l m (transpose p m l Y) (transpose p m m W) ≐
      kernelDimension p f H m l Y U + h := by
  have et := (transpose_mul m l l Y U (pos hf)).eqSymm.eqTrans
    ((transpose_eq p m l e.eqSymm).eqTrans (transpose_mul m m l W Y (pos hf)))
  have shift : Γ ⊢[PRAAx] nullity p l m (transpose p m l Y) ≐ nullity p m l Y + f*h := by
    ipra_rw [hm] using [subst_nullity,subst_transpose]
    exact nullity_transpose l (f*h) Y (prime_of_test hf.andE₁)
  refine Common.mul_cancel_eq (Common.pos_of_one_le hf.andE₂.andE₁) ?_
  exact (kernel_dimension hf et dual).eqSymm.eqTrans (shift.eqTrans
    ((congrAdd (kernel_dimension hf e full) (.eqRefl _)).eqTrans (IPRA.mul_add _ _ _).eqSymm))

/-- U acts on the source of Y and V on the source of its transpose. -/
def kernelImagePair (p f H m l h Y U V j : PTm n) :=
  let b := kernelDimension p f H m l Y U
  let Z := transpose p m l Y
  nullity p m l Y ≐ f*b ⋏ kernelDimension p f H l m Z V ≐ b+h ⋏
    kernelImages p f H m l Y U j ≐ qBinom (pw p f) b j ⋏
    kernelImages p f H l m Z V j ≐ qBinom (pw p f) (b+h) j

ipra_subst kernelImagePair [subst_kernelDimension,subst_nullity,subst_transpose,subst_kernelImages,subst_qBinom]

theorem kernel_image_pair (j : PTm n) (hf : Γ ⊢[PRAAx] valid p f H)
    (hm : Γ ⊢[PRAAx] m ≐ l + f*h)
    (e : Γ ⊢[PRAAx] mul p m m l W Y ≐ mul p m l l Y U)
    (full : Γ ⊢[PRAAx] homCount p l f U (companionMatrix p f H) ≐ pw p l)
    (dual : Γ ⊢[PRAAx] homCount p m f (transpose p m m W) (companionMatrix p f H) ≐ pw p m) :
    Γ ⊢[PRAAx] kernelImagePair p f H m l h Y U (transpose p m m W) j := by
  have dim := kernel_dimension_transpose hf hm e full dual
  refine .andI (kernel_dimension hf e full) (.andI dim (.andI (kernel_images m l Y U j hf) ?_))
  refine (kernel_images l m (transpose p m l Y) (transpose p m m W) j hf).eqTrans ?_
  ipra_rw [dim] using [subst_qBinom]

#print axioms kernel_dimension_transpose
#print axioms kernel_image_pair

end LeanProofs.IPRA.Algebra.FiniteFields

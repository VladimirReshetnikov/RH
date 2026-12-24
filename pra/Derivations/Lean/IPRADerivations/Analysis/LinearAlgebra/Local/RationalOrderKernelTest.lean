import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelNonunit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealDilation

/-! # Testing products in the kernel on the order

For a member X of A, the kernel condition is TX ∈ pA. On the
order every integral column is a member, so reassociation transfers
the kernel condition from XY at T to Y at TX. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBorderScale (border)
open RationalCosetCode (latticeMem latticeMem_congr code_zero_of_product product_of_code_zero)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra (identityMat matEq_refl matEq_symm matEq_trans matMul_id_left)
open RationalMatrixScaling (scaleMat scaleMat_mul_right)
open RationalSelectedTests (algMul_assoc)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T X Y p : PTm n}

theorem order_member (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] latticeMem (identityMat d) d X := by
  have a := order_ideal ord
  exact code_zero_of_product a.andE₁ a.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂ ix ix
    (matEq_symm (matMul_id_left X d one))

theorem kernel_scale_iff (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hp : Γ ⊢[PRAAx] le one p)
    (it : Γ ⊢[PRAAx] integerRect T d one) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mx : Γ ⊢[PRAAx] latticeMem A d X) :
    Γ ⊢[PRAAx] Fm.iff (latticeMem (idealKernel E A d T p) d X)
      (latticeMem (scaleMat (natCode p) A d d) d (algMul E d T X)) := by
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have prod := integer_product ord.andE₂.andE₁ it ix
  refine .iffI ?_ ?_
  · ipra_enter [h] with [ord,a,it,hp,ix,hd,prod]
    ipra_rcases kernel_image ord a it hp ix h as ⟨_,iy,my,eq⟩
    exact member_of_scale a.andE₁ a.andE₂.andE₁ hp hd prod iy my eq
  · have b := dilation_full ord a hp
    ipra_enter [h] with [ord,a,it,hp,ix,mx,hd,prod,b]
    have f := product_of_code_zero b.andE₁ b.andE₂.andE₁ prod h
    have iy := integer_mul a.andE₁ f.andE₁
    have my := code_zero_of_product a.andE₁ a.andE₂.andE₁ hd iy f.andE₁ (matEq_refl _ _ _)
    exact kernel_member ord a it hp ix mx iy my
      (matEq_trans f.andE₂ (scaleMat_mul_right (natCode p) A _ d d one))

theorem order_kernel_iff (ord : Γ ⊢[PRAAx] orderData E e d D) (hp : Γ ⊢[PRAAx] le one p)
    (it : Γ ⊢[PRAAx] integerRect T d one) (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] Fm.iff (latticeMem (idealKernel E (identityMat d) d T p) d X)
      (latticeMem (border p d) d (algMul E d T X)) :=
  kernel_scale_iff ord (order_ideal ord) hp it ix (order_member ord ix)

theorem kernel_reassociate (ord : Γ ⊢[PRAAx] orderData E e d D) (hp : Γ ⊢[PRAAx] le one p)
    (it : Γ ⊢[PRAAx] integerRect T d one) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] Fm.iff (latticeMem (idealKernel E (identityMat d) d T p) d (algMul E d X Y))
      (latticeMem (idealKernel E (identityMat d) d (algMul E d T X) p) d Y) := by
  have base := ord.andE₂.andE₁
  have xy := integer_product base ix iy
  have tx := integer_product base it ix
  refine (order_kernel_iff ord hp it xy).iffTrans
    (.iffTrans ?_ (order_kernel_iff ord hp tx iy).iffSymm)
  have b := dilation_full ord (order_ideal ord) hp
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have i := integer_product base it xy
  have j := integer_product base tx iy
  have eq := algMul_assoc ord.andE₁.andE₁.andE₁ T X Y
  exact .iffI
    (.impI (latticeMem_congr b.andE₁.wk b.andE₂.andE₁.wk hd.wk i.wk j.wk (matEq_symm eq.wk) Prf.hyp0))
    (.impI (latticeMem_congr b.andE₁.wk b.andE₂.andE₁.wk hd.wk j.wk i.wk eq.wk Prf.hyp0))

#print axioms order_member
#print axioms kernel_scale_iff
#print axioms order_kernel_iff
#print axioms kernel_reassociate

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

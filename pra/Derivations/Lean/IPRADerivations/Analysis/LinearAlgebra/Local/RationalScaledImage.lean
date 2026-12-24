import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBinaryIdealProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealDilation

/-! # Members of the image of an ideal under positive integer scaling -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open RationalBlockTriangular (zeroMat)
open RationalCosetCode (witness product_of_code_zero code_zero_of_product)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra (matMul matEq matEq_refl matEq_trans)
open RationalMatrixScaling (scaleMat scaleMat_mul_right)
open RationalSignedInteger (natCode)

variable {M : PRAModel} {x : M.V} {E e d D L r X Y : PTm 1}

theorem InIdeal.unscale (y : InIdeal M x (scaleMat (natCode r) L d d) d Y)
    (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E L d ∈ theory M x)
    (hr : le one r ∈ theory M x) :
    ∃ X, InIdeal M x L d X ∧ matEq Y (scaleMat (natCode r) X d one) d one ∈ theory M x := by
  let w := witness (scaleMat (natCode r) L d d) d Y (zeroMat d one)
  have b := ipra_fact [ord,a,hr] => dilation_full ord a hr
  have p := ipra_fact [b,iy := y.integral,my := y.member] =>
    product_of_code_zero b.andE₁ b.andE₂.andE₁ iy my
  have ix := ipra_fact [a,p] => integer_mul a.andE₁ p.andE₁
  refine ⟨matMul L w d d one,⟨ix,?_⟩,?_⟩
  · ipra_derive [ord,a,p,ix]
    exact code_zero_of_product a.andE₁ a.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
      ix p.andE₁ (matEq_refl _ _ _)
  · exact ipra_fact [p] => matEq_trans p.andE₂ (scaleMat_mul_right (natCode r) L w d d one)

theorem scaled_image_iff (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E L d ∈ theory M x) (hr : le one r ∈ theory M x) :
    InIdeal M x (scaleMat (natCode r) L d d) d Y ↔
      integerRect Y d one ∈ theory M x ∧
        ∃ X, InIdeal M x L d X ∧ matEq Y (scaleMat (natCode r) X d one) d one ∈ theory M x := by
  refine ⟨fun y => ⟨y.integral,y.unscale ord a hr⟩,?_⟩
  rintro ⟨iy,X,z,eq⟩
  refine ⟨iy,?_⟩
  ipra_derive [ord,a,hr,iy,ix := z.integral,mx := z.member,eq]
  exact member_of_scale a.andE₁ a.andE₂.andE₁ hr ord.andE₂.andE₂.andE₂.andE₂ iy ix mx eq

theorem InIdeal.scale (z : InIdeal M x L d X)
    (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E L d ∈ theory M x)
    (hr : le one r ∈ theory M x) :
    InIdeal M x (scaleMat (natCode r) L d d) d (scaleMat (natCode r) X d one) :=
  (scaled_image_iff ord a hr).mpr ⟨ipra_fact [ix := z.integral] => integer_scale r ix,
    X,z,of_derivation .nil (matEq_refl _ _ _)⟩

#print axioms InIdeal.unscale
#print axioms scaled_image_iff
#print axioms InIdeal.scale

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

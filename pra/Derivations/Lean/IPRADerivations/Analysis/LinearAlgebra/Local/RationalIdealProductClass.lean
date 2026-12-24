import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBinaryIdealProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealDilation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeImageTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelClass

/-! # Commutativity and uniqueness of a product class -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalStarAlgebraTraceForm (algMul)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalCosetCode (columnsIn columnsIn_iff)
open RationalCoupled (algMul_comm)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (matEq_trans)

variable {M : PRAModel} {x : M.V} {E e d D A B C X Y : PTm 1} {F Z : PTm 1}

theorem columns_of_members (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E A d ∈ theory M x)
    (inc : ∀ {X}, InIdeal M x A d X → InIdeal M x B d X) :
    columnsIn B A d d ∈ theory M x := by
  apply columnsIn_iff.mpr
  intro j hj
  exact (inc ⟨ipra_fact [a,hj] => integer_column a.andE₁ hj,
    ipra_fact [ord,a,hj] => ideal_column ord a hj⟩).member

theorem IdealProduct.into (h : IdealProduct M x E d A B C) (ord : orderData E e d D ∈ theory M x)
    (f : fullIdeal E F d ∈ theory M x)
    (mul : ∀ {X Y}, InIdeal M x A d X → InIdeal M x B d Y → InIdeal M x F d (algMul E d X Y))
    (z : InIdeal M x C d Z) :
    InIdeal M x F d Z := by
  obtain ⟨_,_,_,_,u,v,w,t,eq⟩ := h.decompose z
  exact ((mul u v).add ord f (mul w t)).congr ord f z.integral eq

theorem IdealProduct.swap (h : IdealProduct M x E d A B C) (ord : orderData E e d D ∈ theory M x) :
    IdealProduct M x E d B A C := by
  refine ⟨h.full,?_,?_⟩
  · intro X Y u v
    exact (h.mul v u).congr ord h.full
      (ipra_fact [ord,ix := u.integral,iy := v.integral] => integer_product ord.andE₂.andE₁ ix iy)
      (ipra_fact [ord] => algMul_comm ord.andE₁.andE₁ Y X)
  · intro Z z
    obtain ⟨X,Y,U,V,u,v,w,t,eq⟩ := h.decompose z
    refine ⟨Y,X,V,U,v,u,t,w,?_⟩
    ipra_derive [ord,eq]
    have c := ord.andE₁.andE₁
    exact matEq_trans (matAdd_congr_matEq (algMul_comm c Y X) (algMul_comm c V U)) eq

theorem IdealProduct.class_eq (h : IdealProduct M x E d A B C) (ord : orderData E e d D ∈ theory M x)
    (g : IdealProduct M x E d A B F) :
    (classIndex E e d D C ≐ classIndex E e d D F) ∈ theory M x := by
  have cf := columns_of_members ord g.full (fun z => g.into ord h.full h.mul z)
  have fc := columns_of_members ord h.full (fun z => h.into ord g.full g.mul z)
  exact ipra_fact [ord,c := h.full,f := g.full,cf,fc] => class_of_columns ord c f cf fc

#print axioms columns_of_members
#print axioms IdealProduct.into
#print axioms IdealProduct.swap
#print axioms IdealProduct.class_eq

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

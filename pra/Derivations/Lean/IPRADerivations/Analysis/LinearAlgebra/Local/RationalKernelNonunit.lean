import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelDegree
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeIndexEquality
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderIdeal
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # A nonzero residue gives a kernel of index at least two

A kernel of index one contains every member of the original ideal.
For the order, testing the algebra unit then puts the multiplier in pO. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_neg_iff)
open RationalBorderScale (border)
open RationalCosetCode (latticeMem sameLattice_of_index sameLattice_symm sameLattice_mem)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (identityMat matEq_symm matEq_trans)
open RationalStarAlgebraTraceForm (algCoords_regRep)

section
variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T p X : PTm n}

theorem kernel_member_of_degree_one (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hp : Γ ⊢[PRAAx] le one p) (eq : Γ ⊢[PRAAx] kernelDegree E A d T p ≐ one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (mx : Γ ⊢[PRAAx] latticeMem A d X) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E A d T p) d X := by
  ipra_rcases kernel_data ord a it hp as ⟨ik,pk,inc⟩
  have vol := (subideal_index (kernel_full ord a it hp) a inc).andE₂
  have same : Γ ⊢[PRAAx] weight A d ≐ weight (idealKernel E A d T p) d :=
    ipra_chain [← Common.mul_one_right (weight A d),congrMul (.eqRefl _) eq.eqSymm,vol]
  have span := sameLattice_of_index a.andE₁ a.andE₂.andE₁ ik inc same
  exact sameLattice_mem ik pk a.andE₁ a.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂ ix
    (sameLattice_symm span) mx

theorem border_of_degree_one (ord : Γ ⊢[PRAAx] orderData E e d D)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hp : Γ ⊢[PRAAx] le one p)
    (eq : Γ ⊢[PRAAx] kernelDegree E (identityMat d) d T p ≐ one) :
    Γ ⊢[PRAAx] latticeMem (border p d) d T := by
  have a := order_ideal ord
  have ie := ord.andE₂.andE₂.andE₁
  have mem := kernel_member_of_degree_one ord a it hp eq ie (order_unit ord).andE₁
  ipra_rcases kernel_image ord a it hp ie mem as ⟨_,iy,my,ty⟩
  have unit := algCoords_regRep E e d T ord.andE₁.andE₁.andE₁
  exact member_of_scale a.andE₁ a.andE₂.andE₁ hp ord.andE₂.andE₂.andE₂.andE₂ it iy my
    (matEq_trans (matEq_symm unit) ty)

theorem kernel_nonunit (ord : Γ ⊢[PRAAx] orderData E e d D)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hp : Γ ⊢[PRAAx] le one p)
    (off : Γ ⊢[PRAAx] neg (latticeMem (border p d) d T)) :
    Γ ⊢[PRAAx] le two (kernelDegree E (identityMat d) d T p) := by
  have a := order_ideal ord
  have inc := (kernel_data ord a it hp).andE₂.andE₂
  refine Order.lt_of_le_of_ne (subideal_index (kernel_full ord a it hp) a inc).andE₁ ?_
  exact .impI (off.wk.impE (border_of_degree_one ord.wk it.wk hp.wk Prf.hyp0.eqSymm))

end

theorem kernel_nonunit_at {M : PRAModel} {x : M.V} {E e d D T p : PTm 1}
    (ord : orderData E e d D ∈ theory M x)
    (it : integerRect T d one ∈ theory M x) (hp : le one p ∈ theory M x)
    (off : latticeMem (border p d) d T ∉ theory M x) :
    le two (kernelDegree E (identityMat d) d T p) ∈ theory M x := by
  ipra_derive [ord,it,hp,nz := mem_neg_iff.mpr off]
  exact kernel_nonunit ord it hp nz

#print axioms kernel_member_of_degree_one
#print axioms border_of_degree_one
#print axioms kernel_nonunit
#print axioms kernel_nonunit_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

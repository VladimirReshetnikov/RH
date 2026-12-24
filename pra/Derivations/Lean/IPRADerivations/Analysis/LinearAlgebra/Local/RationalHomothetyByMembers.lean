import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBinaryIdealProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealClassIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelImageColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeImageTest

/-! # A homothety from maps on ideal members

Both directions give integral factorizations by testing every image
of a named column. The witnesses may depend on the individual member. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalCosetCode (code_zero_of_product chain_full member_of_chain factor_of_images
  factorMatrix sameLattice)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_mul integer_regular)
open RationalMatrixAlgebra (matEq matEq_refl matEq_trans matEq_symm matMul matMul_assoc)
open RationalMatrixScaling (scaleMat scaleMat_mul_right)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul regRep)

variable {M : PRAModel} {x : M.V} {E e d D A B u r V : PTm 1}

private theorem image_in_ideal (hd : le one d ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x) (iv : integerRect V d one ∈ theory M x) :
    InIdeal M x A d (matMul A V d d one) := by
  have i := ipra_fact [a,iv] => integer_mul a.andE₁ iv
  exact ⟨i, ipra_fact [a,hd,i,iv] =>
    code_zero_of_product a.andE₁ a.andE₂.andE₁ hd i iv (matEq_refl _ _ _)⟩

theorem class_of_member_maps (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x) (b : fullIdeal E B d ∈ theory M x)
    (iu : integerRect u d one ∈ theory M x) (lu : neg (vecZero u d) ∈ theory M x)
    (hr : le one r ∈ theory M x)
    (forward : ∀ {Z}, InIdeal M x B d Z → ∃ Z', InIdeal M x A d Z' ∧
      matEq (algMul E d u Z) (scaleMat (natCode r) Z' d one) d one ∈ theory M x)
    (back : ∀ {Z'}, InIdeal M x A d Z' → ∃ Z, InIdeal M x B d Z ∧
      matEq (algMul E d u Z) (scaleMat (natCode r) Z' d one) d one ∈ theory M x) :
    (classIndex E e d D A ≐ classIndex E e d D B) ∈ theory M x := by
  let L := multiplied E B d u
  let S := scaleMat (natCode r) A d d
  have hd := ipra_fact [ord] => ord.andE₂.andE₂.andE₂.andE₂
  have ilp := ipra_fact [ord,iu,lu,b] => chain_full (integer_regular ord.andE₂.andE₁ iu)
    (norm_nonzero ord.andE₁ lu) b.andE₁ b.andE₂.andE₁
  obtain ⟨il,pl⟩ := mem_and_iff.mp ilp
  have is' := ipra_fact [a] => integer_scale r a.andE₁
  have ps := ipra_fact [a,hr] => scale_positive a.andE₁ a.andE₂.andE₁ hr
  have f := factor_of_images is' ps hd il fun V iv => by
    obtain ⟨Z',z,eq⟩ := forward (image_in_ideal hd b iv)
    ipra_derive [a,hr,hd,il,iv,iz := z.integral,mz := z.member,eq]
    exact member_of_scale a.andE₁ a.andE₂.andE₁ hr hd (integer_mul il iv) iz mz
      (matEq_trans (matMul_assoc (regRep E d u) B V d d d one) eq)
  have g := factor_of_images il pl hd is' fun V iv => by
    obtain ⟨Z,z,eq⟩ := back (image_in_ideal hd a iv)
    ipra_derive [ord,iu,lu,b,hd,is',iv,iz := z.integral,mz := z.member,eq]
    exact member_of_chain (integer_regular ord.andE₂.andE₁ iu) (norm_nonzero ord.andE₁ lu)
      b.andE₁ b.andE₂.andE₁ hd (integer_mul is' iv) iz mz
      (matEq_trans (scaleMat_mul_right (natCode r) A V d d one) (matEq_symm eq))
  ipra_derive [ord,a,b,hr,lu,f,g]
  have span : _ ⊢[PRAAx] sameLattice L S d (factorMatrix L S d d) (factorMatrix S L d d) :=
    ipra_and [g.andE₁,f.andE₁,g.andE₂,f.andE₂]
  exact classIndex_eq ord a b (equivalent_of_span ord a b hr lu span)

#print axioms class_of_member_maps

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

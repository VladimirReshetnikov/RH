import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFilterMembership
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeImageTest

/-! # Integral matrix coordinates for a map between ideals -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra
open LeanProofs.IPRA.Foundations.GeneratedModels (mem_and_iff)
open RationalCosetCode (code_zero_of_product factor_of_images factorMatrix)

variable {M : PRAModel} {x : M.V} {E e d D L R P V : PTm 1}

theorem full_image (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E L d ∈ theory M x)
    (iv : integerRect V d one ∈ theory M x) :
    InIdeal M x L d (matMul L V d d one) := by
  have i := ipra_fact [a,iv] => integer_mul a.andE₁ iv
  refine ⟨i,?_⟩
  ipra_derive [a,ord,i,iv]
  exact code_zero_of_product a.andE₁ a.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂ i iv (matEq_refl _ _ _)

theorem MapsIdeal.factor (map : MapsIdeal M x L R d P) (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E L d ∈ theory M x) (b : fullIdeal E R d ∈ theory M x)
    (ip : integerRect P d d ∈ theory M x) :
    let G := matMul P L d d d
    let W := factorMatrix R G d d
    integerRect W d d ∈ theory M x ∧ matEq G (matMul R W d d d) d d ∈ theory M x := by
  intro G W
  have ig := ipra_fact [ip,a] => integer_mul ip a.andE₁
  have hd := ipra_fact [ord] => ord.andE₂.andE₂.andE₂.andE₂
  have f := factor_of_images (ipra_fact [b] => b.andE₁) (ipra_fact [b] => b.andE₂.andE₁) hd ig
    fun V iv => by
      have y := map (full_image ord a iv)
      have iy := ipra_fact [ig,iv] => integer_mul ig iv
      exact (y.congr ord b iy (by
        ipra_derive []
        exact matEq_symm (matMul_assoc P L V d d d one))).member
  obtain ⟨iw,eq⟩ := mem_and_iff.mp f
  exact ⟨iw,ipra_fact [eq] => matEq_symm eq⟩

#print axioms full_image
#print axioms MapsIdeal.factor

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

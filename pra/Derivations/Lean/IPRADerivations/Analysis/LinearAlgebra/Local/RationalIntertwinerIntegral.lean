import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntertwinerIdeal
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntertwinerAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelImageColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderMaximalAt

/-! # Removing a denominator by maximality of the order -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalBorderScale (border)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (regRep)

variable {M : PRAModel} {x : M.V} {E e D d h m W u Y B X : PTm 1}

theorem integral_of_intertwining (ord : orderData E e d D ∈ theory M x)
    (max : MaximalAt M x E d m) (hm : le one m ∈ theory M x)
    (iw : integerRect W d h ∈ theory M x) (iu : integerRect u h one ∈ theory M x)
    (iy : integerRect Y d one ∈ theory M x) (ib : integerRect B h h ∈ theory M x)
    (unit : matEq (matMul W u d h one) (scaleMat (natCode m) e d one) d one ∈ theory M x)
    (link : matEq (matMul (regRep E d Y) W d d h)
      (scaleMat (natCode m) (matMul W B d h h) d h) d h ∈ theory M x) :
    latticeMem (border m d) d Y ∈ theory M x := by
  have a := ipra_fact [ord,iw,hm] => intertwiner_ideal ord iw hm
  by_contra off
  obtain ⟨Z,iz,mz,miss⟩ := max.witness ord hm a iy off
  apply miss
  ipra_derive [ord,iw,hm,iu,iy,ib,unit,link,iz,mz,a]
  have t := intertwiner_factor ord iw hm iz mz
  have k := intertwiner_action ord hm unit link t.andE₂
  have iv := integer_mul t.andE₁ (integer_mul ib iu)
  have mv := intertwiner_member ord iw hm iv (integer_mul t.andE₁ ib) k.andE₂
  exact member_of_scale a.andE₁ a.andE₂.andE₁ hm ord.andE₂.andE₂.andE₂.andE₂
    (integer_product ord.andE₂.andE₁ iy iz) iv mv k.andE₁

#print axioms integral_of_intertwining

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

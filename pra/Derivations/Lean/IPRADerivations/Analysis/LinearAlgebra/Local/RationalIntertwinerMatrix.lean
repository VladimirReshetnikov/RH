import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntertwinerIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralDivision

/-! # Integral images of an action on a maximal order -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalBorderScale (border)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect integer_mul integer_regular)
open RationalMatrixAlgebra (matEq matMul subst_matEq subst_matMul)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (regRep subst_regRep)

variable {M : PRAModel} {x : M.V} {E e D d h m W u F C X : PTm 1}

def intertwines {n : ℕ} (E F W d h m X : PTm n) :=
  matEq (matMul (regRep E d (matMul W X d h one)) W d d h)
    (scaleMat (natCode m) (matMul W (regRep F h X) d h h) d h) d h

ipra_subst intertwines [subst_matEq,subst_matMul,subst_regRep,subst_scaleMat,subst_natCode]

theorem integral_image (ord : orderData E e d D ∈ theory M x)
    (max : MaximalAt M x E d m) (hm : le one m ∈ theory M x)
    (source : orderData F u h C ∈ theory M x) (iw : integerRect W d h ∈ theory M x)
    (unit : matEq (matMul W u d h one) (scaleMat (natCode m) e d one) d one ∈ theory M x)
    (ix : integerRect X h one ∈ theory M x) (link : intertwines E F W d h m X ∈ theory M x) :
    latticeMem (border m d) d (matMul W X d h one) ∈ theory M x := by
  have iu := ipra_fact [source] => source.andE₂.andE₂.andE₁
  have iy := ipra_fact [iw,ix] => integer_mul iw ix
  have ib := ipra_fact [source,ix] => integer_regular source.andE₂.andE₁ ix
  exact integral_of_intertwining ord max hm iw iu iy ib unit link

theorem integral_matrix (ord : orderData E e d D ∈ theory M x)
    (max : MaximalAt M x E d m) (hm : le one m ∈ theory M x)
    (source : orderData F u h C ∈ theory M x) (iw : integerRect W d h ∈ theory M x)
    (unit : matEq (matMul W u d h one) (scaleMat (natCode m) e d one) d one ∈ theory M x)
    (link : ∀ X, integerRect X h one ∈ theory M x → intertwines E F W d h m X ∈ theory M x) :
    integerRect (divideMatrix W d h m) d h ∈ theory M x ∧
      matEq W (scaleMat (natCode m) (divideMatrix W d h m) d h) d h ∈ theory M x := by
  have hd := ipra_fact [ord] => ord.andE₂.andE₂.andE₂.andE₂
  exact divideMatrix_spec hm hd iw fun V iv =>
    integral_image ord max hm source iw unit iv (link V iv)

#print axioms subst_intertwines

#print axioms integral_image
#print axioms integral_matrix

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

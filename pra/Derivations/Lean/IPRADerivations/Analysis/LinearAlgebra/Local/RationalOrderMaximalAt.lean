import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeImageTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelClass

/-! # Detecting a multiplier outside pO on each full ideal

Under the local maximality hypothesis, T outside pO must send
some generator of A outside pA. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalBorderScale (border)
open RationalCosetCode (columnsIn columnsIn_iff latticeMem latticeMem_congr)
open RationalIntegralBlocks (integerRect integer_mul integer_regular)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (matEq matEq_trans matEq_symm matMul_assoc matMul_congr_right)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul colOfMat regRep stdCol matMul_stdCol)

theorem multiplied_column {n : ℕ} {Γ : List (Fm PTm n)} {d j : PTm n}
    (E A T : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] matEq (algMul E d T (colOfMat A j d))
      (colOfMat (multiplied E A d T) j d) d one := by
  exact ipra_chain matEq_trans [
    matMul_congr_right (regRep E d T) d d one (matEq_symm (matMul_stdCol A d d j hj)),
    matEq_symm (matMul_assoc (regRep E d T) A (stdCol d j) d d d one),
    matMul_stdCol (multiplied E A d T) d d j hj]

def MaximalAt (M : PRAModel) (x : M.V) (E d p : PTm 1) : Prop :=
  ∀ {A T : PTm 1}, fullIdeal E A d ∈ theory M x → integerRect T d one ∈ theory M x →
    columnsIn (scaleMat (natCode p) A d d) (multiplied E A d T) d d ∈ theory M x →
    latticeMem (border p d) d T ∈ theory M x

theorem MaximalAt.witness {M : PRAModel} {x : M.V} {E e d D A T p : PTm 1}
    (h : MaximalAt M x E d p) (ord : orderData E e d D ∈ theory M x)
    (hp : le one p ∈ theory M x) (a : fullIdeal E A d ∈ theory M x)
    (it : integerRect T d one ∈ theory M x) (off : latticeMem (border p d) d T ∉ theory M x) :
    ∃ S, integerRect S d one ∈ theory M x ∧ latticeMem A d S ∈ theory M x ∧
      latticeMem (scaleMat (natCode p) A d d) d (algMul E d T S) ∉ theory M x := by
  by_contra none
  refine off (h a it (columnsIn_iff.mpr ?_))
  intro j hj
  have is' : integerRect (colOfMat A j d) d one ∈ theory M x :=
    ipra_fact [a,hj] => integer_column a.andE₁ hj
  have ms := ipra_fact [ord,a,hj] => ideal_column ord a hj
  have hit : latticeMem (scaleMat (natCode p) A d d) d (algMul E d T (colOfMat A j d)) ∈
      theory M x := Classical.byContradiction fun miss => none ⟨_,is',ms,miss⟩
  ipra_derive [ord,hp,a,it,hj,is',hit]
  have b := dilation_full ord a hp
  have base := ord.andE₂.andE₁
  exact latticeMem_congr b.andE₁ b.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    (integer_product base it is') (integer_column (integer_mul (integer_regular base it) a.andE₁) hj)
    (multiplied_column E A T hj) hit

#print axioms multiplied_column
#print axioms MaximalAt.witness

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

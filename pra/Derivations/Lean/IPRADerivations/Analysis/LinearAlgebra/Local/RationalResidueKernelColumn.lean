import IPRADerivations.Core.Conjunction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeImageTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # A kernel column from a collision of matrix residues

Distinct matrix residues have a difference whose image is not contained
in p times the full lattice. Applying both the difference and the quotient
of the colliding images to the same column gives the kernel witness. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalBorderScale (border)
open RationalCoprimeResidue (weight_border)
open RationalDivision (rationalEq_refl)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_add integer_neg integer_border integer_mul)
open RationalLatticeBox (rectKey rectKey_same rectKey_quotient rectQuotient)
open RationalMatrixAlgebra (identityMat matMul matEq matEq_symm matEq_trans matMul_id_left
  matMul_replace_left)
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq scaleMat_mul_right)
open RationalMatrixTraceAndProjectors (matSub matMul_sub_right)
open GaussianRationalSyntheticBounds (natCode)

section Matrix

variable {n : ℕ} {Γ : List (Fm PTm n)} {B U V T d p : PTm n}

theorem rectKey_of_factor (hp : Γ ⊢[PRAAx] le one p)
    (iu : Γ ⊢[PRAAx] integerRect U d d) (iv : Γ ⊢[PRAAx] integerRect V d d)
    (it : Γ ⊢[PRAAx] integerRect T d d)
    (eq : Γ ⊢[PRAAx] matEq (matMul (border p d) T d d d) (matSub U V d d) d d) :
    Γ ⊢[PRAAx] rectKey U d d p ≐ rectKey V d d p := by
  apply rectKey_same hp iu iv it
  exact ipra_chain matEq_trans [matEq_symm eq,scaleMat_mul_right (natCode p) (identityMat d) T d d d,
    scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left T d d)]

private theorem collision_image (hp : Γ ⊢[PRAAx] le one p)
    (ib : Γ ⊢[PRAAx] integerRect B d d)
    (iu : Γ ⊢[PRAAx] integerRect U d d) (iv : Γ ⊢[PRAAx] integerRect V d d)
    (it : Γ ⊢[PRAAx] integerRect T d one)
    (hit : Γ ⊢[PRAAx] rectKey (matMul B U d d d) d d p ≐ rectKey (matMul B V d d d) d d p) :
    let Z := matMul (matSub U V d d) T d d one
    let Q := rectQuotient p (matMul B U d d d) (matMul B V d d d) d d
    let Y := matMul Q T d d one
    Γ ⊢[PRAAx] integerRect Z d one ⋏ integerRect Y d one ⋏
      matEq (matMul B Z d d one) (scaleMat (natCode p) Y d one) d one := by
  intro Z Q Y
  have q := rectKey_quotient hp (integer_mul ib iu) (integer_mul ib iv) hit
  have eq := matEq_trans (matMul_sub_right B U V d d d) q.andE₂
  exact ipra_and [integer_mul (integer_add iu (integer_neg iv)) it,integer_mul q.andE₁ it,
    matEq_trans (matMul_replace_left T one eq) (scaleMat_mul_right (natCode p) Q T d d one)]

end Matrix

variable {M : PRAModel} {x : M.V} {B U V d p : PTm 1}

theorem separating_column (hd : le one d ∈ theory M x) (hp : le one p ∈ theory M x)
    (iu : integerRect U d d ∈ theory M x) (iv : integerRect V d d ∈ theory M x)
    (ne : (rectKey U d d p ≐ rectKey V d d p) ∉ theory M x) :
    ∃ T, integerRect T d one ∈ theory M x ∧
      latticeMem (border p d) d (matMul (matSub U V d d) T d d one) ∉ theory M x := by
  by_contra none
  apply ne
  have ia : integerRect (border p d) d d ∈ theory M x := by
    ipra_derive []
    exact integer_border p d
  have pa : le one (weight (border p d) d) ∈ theory M x := by
    ipra_derive [hp]
    exact le_congr (.eqRefl one) (weight_border p d).eqSymm (pw_one_le hp d)
  have ig : integerRect (matSub U V d d) d d ∈ theory M x :=
    ipra_fact [iu,iv] => integer_add iu (integer_neg iv)
  have f := factor_of_images ia pa hd ig fun T it =>
    Classical.byContradiction fun miss => none ⟨T,it,miss⟩
  exact ipra_fact [hp,iu,iv,f] => rectKey_of_factor hp iu iv f.andE₁ f.andE₂

theorem kernel_column (hd : le one d ∈ theory M x) (hp : le one p ∈ theory M x)
    (ib : integerRect B d d ∈ theory M x)
    (iu : integerRect U d d ∈ theory M x) (iv : integerRect V d d ∈ theory M x)
    (hit : (rectKey (matMul B U d d d) d d p ≐ rectKey (matMul B V d d d) d d p) ∈ theory M x)
    (ne : (rectKey U d d p ≐ rectKey V d d p) ∉ theory M x) :
    ∃ Z Y, integerRect Z d one ∈ theory M x ∧ integerRect Y d one ∈ theory M x ∧
      latticeMem (border p d) d Z ∉ theory M x ∧
      matEq (matMul B Z d d one) (scaleMat (natCode p) Y d one) d one ∈ theory M x := by
  obtain ⟨T,it,off⟩ := separating_column hd hp iu iv ne
  have f := ipra_fact [hp,ib,iu,iv,it,hit] => collision_image hp ib iu iv it hit
  obtain ⟨iz,rest⟩ := mem_and_iff.mp f
  obtain ⟨iy,eq⟩ := mem_and_iff.mp rest
  exact ⟨_,_,iz,iy,off,eq⟩

#print axioms rectKey_of_factor
#print axioms separating_column
#print axioms kernel_column

end LeanProofs.IPRA.Analysis.RationalCosetCode

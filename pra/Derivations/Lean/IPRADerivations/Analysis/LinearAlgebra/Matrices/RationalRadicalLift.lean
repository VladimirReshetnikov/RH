import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRealBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrimeSplitting
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRadicalLinear

/-! # Lifting rational labels to the radical

Insert X as X ⊗ I and take the block from the complementary summand
to the image of P. Solving the commutator for this block gives a
rational-linear function of X, so its values on matrix units suffice. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalRadicalConjugacy

open_ipra
open RationalBlockAlgebraDeterminant
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_zero_right zeroMat)
open RationalIndependentColumns (complement subst_complement)
open RationalKroneckerProduct (matKron subst_matKron matKron_add_left matKron_scale_left
  matKron_zero_left matKron_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalPrimeSplitting (summand subst_summand resolved coef subst_coef deg subst_deg)
open RationalStarAlgebraTraceForm (isCommRatAlg inRegAlg_id)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a K m h t X Y Z c : PTm n}

def label (K m h t X : PTm n) :=
  let b := m*h
  let P := summand K m h t
  matMul (matMul P (matKron X (identityMat h) m m h h) b b b) (complement P b) b b b

def response (K m h t X : PTm n) :=
  solution K (coef t) (label K m h t X) m h (deg t)

ipra_subst label [subst_summand,subst_matMul,subst_matKron,subst_identityMat,subst_complement]
ipra_subst response [subst_solution,subst_coef,subst_label,subst_deg]

theorem label_spec (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (out : Γ ⊢[PRAAx] resolved E a K m h t) (X : PTm n) :
    Γ ⊢[PRAAx] isBlockAlgMat E a m m h (label K m h t X) ⋏
      inRadical (summand K m h t) (label K m h t X) (m*h) := by
  have hp := out.andE₂.andE₁
  have hc := isBlockAlgMat_sub (isBlockAlgMat_id E a m h alg.andE₁) hp
  have hx := isBlockAlgMat_matKron X _ E a m m h (inRegAlg_id E a h alg.andE₁)
  exact .andI (isBlockAlgMat_matMul alg.andE₁ (isBlockAlgMat_matMul alg.andE₁ hp hx) hc)
    (block _ out.andE₂.andE₂.andE₁)

theorem label_congr (K h t : PTm n) (eq : Γ ⊢[PRAAx] matEq X Y m m) :
    Γ ⊢[PRAAx] matEq (label K m h t X) (label K m h t Y) (m*h) (m*h) :=
  matMul_congr_left _ _ _ _ (matMul_congr_right _ _ _ _
    (matKron_congr_matEq eq (matEq_refl (identityMat h) h h)))

theorem label_sum (K h t : PTm n) (eq : Γ ⊢[PRAAx] matEq Z (matAdd X (scaleMat c Y m m) m m) m m) :
    let b := m*h
    Γ ⊢[PRAAx] matEq (label K m h t Z)
      (matAdd (label K m h t X) (scaleMat c (label K m h t Y) b b) b b) b b := by
  intro b
  have sum := matEq_trans (matKron_add_left X (scaleMat c Y m m) (identityMat h) m m h h (Γ := Γ))
    (matAdd_congr_matEq (matEq_refl _ _ _) (matKron_scale_left c Y (identityMat h) m m h h))
  refine matEq_trans (label_congr K h t eq) ?_
  unfold label
  let P := summand K m h t
  refine matEq_trans (matMul_congr_left (complement P b) b b b (matMul_congr_right P b b b sum)) ?_
  ipra_mat_expr

theorem response_spec (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (out : Γ ⊢[PRAAx] resolved E a K m h t) (X : PTm n) :
    let b := m*h
    let D := response K m h t X
    Γ ⊢[PRAAx] isBlockAlgMat E a m m h D ⋏ inRadical (summand K m h t) D b ⋏
      matEq (matAdd (matMul K D b b b) (label K m h t X) b b) (matMul D K b b b) b b := by
  have y := label_spec alg out X
  exact solve alg out.andE₁ hk y.andE₁ y.andE₂

theorem response_congr (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (out : Γ ⊢[PRAAx] resolved E a K m h t) (eq : Γ ⊢[PRAAx] matEq X Y m m) :
    Γ ⊢[PRAAx] matEq (response K m h t X) (response K m h t Y) (m*h) (m*h) := by
  have x := label_spec alg out X
  have y := label_spec alg out Y
  exact solution_congr alg out.andE₁ hk x.andE₁ y.andE₁ x.andE₂ y.andE₂ (label_congr K h t eq)

theorem response_zero (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K) (out : Γ ⊢[PRAAx] resolved E a K m h t) :
    let b := m*h
    Γ ⊢[PRAAx] matEq (response K m h t (zeroMat m m)) (zeroMat b b) b b := by
  intro b
  have z : Γ ⊢[PRAAx] matEq (label K m h t (zeroMat m m)) (zeroMat b b) b b := by
    unfold label
    ipra_mat_expr [matKron_zero_left (identityMat h) m m h h (Γ := Γ)]
  ipra_obtain ⟨mem,rad,eq⟩ := response_spec alg hk out (zeroMat m m)
  exact homogeneous alg out.andE₁ mem rad (ipra_chain matEq_trans [
    matEq_symm (matAdd_zero_right _ b b),matAdd_congr_matEq (matEq_refl _ _ _) (matEq_symm z),eq])

theorem response_sum (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K) (out : Γ ⊢[PRAAx] resolved E a K m h t)
    (eq : Γ ⊢[PRAAx] matEq Z (matAdd X (scaleMat c Y m m) m m) m m) :
    let b := m*h
    Γ ⊢[PRAAx] matEq (response K m h t Z)
      (matAdd (response K m h t X) (scaleMat c (response K m h t Y) b b) b b) b b := by
  have x := label_spec alg out X
  have y := label_spec alg out Y
  have z := label_spec alg out Z
  have cy := isBlockAlgMat_scale c y.andE₁
  have ry := radical_scale c y.andE₂
  exact ipra_chain matEq_trans [
    solution_congr alg out.andE₁ hk z.andE₁ (isBlockAlgMat_add x.andE₁ cy) z.andE₂
      (radical_add x.andE₂ ry) (label_sum K h t eq),
    solution_add alg out.andE₁ hk x.andE₁ cy x.andE₂ ry,
    matAdd_congr_matEq (matEq_refl _ _ _) (solution_scale c alg out.andE₁ hk y.andE₁ y.andE₂)]

#print axioms label_spec
#print axioms label_congr
#print axioms label_sum
#print axioms response_spec
#print axioms response_congr
#print axioms response_zero
#print axioms response_sum

end LeanProofs.IPRA.Analysis.RationalRadicalConjugacy

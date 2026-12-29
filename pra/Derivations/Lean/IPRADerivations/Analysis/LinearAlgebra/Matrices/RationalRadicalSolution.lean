import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMonicConjugacy

/-! # Inverting the commutator on the radical

For an off-diagonal block Y, subtract the projector of K+Y from
that of K. The result D solves KD + Y = DK. Naturality also kills
the homogeneous kernel among algebra-linear off-diagonal blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 20500

namespace LeanProofs.IPRA.Analysis.RationalRadicalConjugacy

open_ipra


open RationalBlockAlgebraDeterminant
open RationalBlockKrylov (split subst_split split_commutes split_conjugacy split_intertwine)
open RationalBlockTriangular
open RationalCyclicAction (commutes flip)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_cancel_right)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K C P Y Z b E a m h d : PTm n}

theorem radical_neg (z : Γ ⊢[PRAAx] inRadical P Z b) :
    Γ ⊢[PRAAx] inRadical P (matNeg Z b b) b := by
  refine .andI ?_ ?_ <;> ipra_mat_expr [z.andE₁,z.andE₂]

theorem radical_mul (kp : Γ ⊢[PRAAx] commutes K P b)
    (z : Γ ⊢[PRAAx] inRadical P Z b) :
    Γ ⊢[PRAAx] inRadical P (matMul Z K b b b) b := by
  refine .andI (matMul_replace_left K b z.andE₁) ?_
  exact ipra_chain matEq_trans [matMul_assoc Z K P b b b b,
    matMul_congr_right Z b b b kp,matMul_zero_pair_left K b z.andE₂]

theorem commutator_of_conjugacy (kp : Γ ⊢[PRAAx] commutes K P b)
    (z : Γ ⊢[PRAAx] inRadical P Z b)
    (eq : Γ ⊢[PRAAx] matEq (matMul (matMul (complement Z b) K b b b) (shear Z b) b b b)
      (matAdd K Y b b) b b) :
    let D := matNeg Z b b
    Γ ⊢[PRAAx] matEq (matAdd (matMul K D b b b) Y b b) (matMul D K b b b) b b := by
  have delta : Γ ⊢[PRAAx] matEq (matSub (matMul K Z b b b) (matMul Z K b b b) b b) Y b b := by
    refine matAdd_cancel_right (S := K) (matEq_trans ?_ (matEq_trans eq (matAdd_comm _ _ _ _)))
    unfold complement shear
    ipra_mat_expr [product_zero (radical_mul kp z) z]
  intro D
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_symm delta)) ?_
  unfold D
  ipra_mat_expr

def solution (K C Y m h d : PTm n) :=
  let b := m*h
  let P := split K C m h d
  let Q := split (matAdd K Y b b) C m h d
  matNeg (matSub Q P b b) b b

ipra_subst solution [subst_matNeg,subst_matSub,subst_split,subst_matAdd]

theorem solve (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a m m h Y)
    (rad : Γ ⊢[PRAAx] inRadical (split K C m h d) Y (m*h)) :
    let b := m*h
    let D := solution K C Y m h d
    Γ ⊢[PRAAx] isBlockAlgMat E a m m h D ⋏ inRadical (split K C m h d) D b ⋏
      matEq (matAdd (matMul K D b b b) Y b b) (matMul D K b b b) b b := by
  have kp := split_commutes alg hc hk
  ipra_obtain ⟨mem,z,eq⟩ := split_conjugacy alg hc hk (isBlockAlgMat_add hk hy)
    (add_intertwiners kp rad)
  exact .andI (isBlockAlgMat_neg mem) (.andI (radical_neg z) (commutator_of_conjugacy kp z eq))

theorem homogeneous (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a m m h Y)
    (rad : Γ ⊢[PRAAx] inRadical (split K C m h d) Y (m*h))
    (eq : Γ ⊢[PRAAx] commutes K Y (m*h)) :
    Γ ⊢[PRAAx] matEq Y (zeroMat (m*h) (m*h)) (m*h) (m*h) :=
  ipra_chain matEq_trans [matEq_symm rad.andE₁,
    matEq_symm (split_intertwine alg hc hy (flip eq)),rad.andE₂]

#print axioms radical_neg
#print axioms radical_mul
#print axioms commutator_of_conjugacy
#print axioms solve
#print axioms homogeneous

end LeanProofs.IPRA.Analysis.RationalRadicalConjugacy

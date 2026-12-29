import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Core.Chain

/-! # Radical conjugation by a difference of projectors

Given a projector P commuting with K, a radical perturbation Y maps
into the image of P and kills that image. The operators K and K + Y
then agree on the image and on the quotient. If Q commutes with the
new operator and projects onto the same image, I + Q − P conjugates
the two operators. The same argument covers right multiplication by
I + Y. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalRadicalConjugacy

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq zeroMat subst_zeroMat
  matMul_zero_pair_left)
open RationalCyclicAction (commutes)
open RationalIndependentColumns (idempotent complement subst_complement)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left matMul_add_right)
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K L P Q X Y m : PTm n}

def inRadical (P Y m : PTm n) :=
  matEq (matMul P Y m m m) Y m m ⋏ matEq (matMul Y P m m m) (zeroMat m m) m m

def shear (Y m : PTm n) := matAdd (identityMat m) Y m m

def intertwiners (K L P m : PTm n) :=
  matEq (matMul L P m m m) (matMul P K m m m) m m ⋏
  matEq (matMul (complement P m) L m m m) (matMul K (complement P m) m m m) m m

ipra_subst inRadical [subst_matEq,subst_matMul,subst_zeroMat]
ipra_subst shear [subst_matAdd,subst_identityMat]
ipra_subst intertwiners [subst_matEq,subst_matMul,subst_complement]

theorem block (X : PTm n) (p : Γ ⊢[PRAAx] idempotent P m) :
    Γ ⊢[PRAAx] inRadical P (matMul (matMul P X m m m) (complement P m) m m m) m := by
  unfold idempotent at p
  unfold inRadical complement
  refine .andI ?_ ?_ <;> ipra_mat_expr [p]

theorem product_zero (x : Γ ⊢[PRAAx] inRadical P X m) (y : Γ ⊢[PRAAx] inRadical P Y m) :
    Γ ⊢[PRAAx] matEq (matMul X Y m m m) (zeroMat m m) m m :=
  matEq_trans (matMul_congr_right X m m m (matEq_symm y.andE₁))
    (matMul_zero_pair_left Y m x.andE₂)

theorem shear_mul (x : Γ ⊢[PRAAx] inRadical P X m) (y : Γ ⊢[PRAAx] inRadical P Y m) :
    Γ ⊢[PRAAx] matEq (matMul (shear X m) (shear Y m) m m m) (shear (matAdd X Y m m) m) m m := by
  unfold shear
  ipra_mat_expr [product_zero x y]

theorem shear_inverse (y : Γ ⊢[PRAAx] inRadical P Y m) :
    Γ ⊢[PRAAx] matEq (matMul (complement Y m) (shear Y m) m m m) (identityMat m) m m ⋏
      matEq (matMul (shear Y m) (complement Y m) m m m) (identityMat m) m m := by
  unfold shear complement
  refine .andI ?_ ?_ <;> ipra_mat_expr [product_zero y y]

theorem add_intertwiners (h : Γ ⊢[PRAAx] commutes K P m) (y : Γ ⊢[PRAAx] inRadical P Y m) :
    Γ ⊢[PRAAx] intertwiners K (matAdd K Y m m) P m := by
  unfold commutes at h
  unfold intertwiners complement
  refine .andI ?_ ?_
  · ipra_mat_expr [h,y.andE₂]
  · ipra_mat_expr [h,y.andE₁]

theorem shear_intertwiners (h : Γ ⊢[PRAAx] commutes K P m) (y : Γ ⊢[PRAAx] inRadical P Y m) :
    Γ ⊢[PRAAx] intertwiners K (matMul K (shear Y m) m m m) P m := by
  unfold commutes at h
  unfold intertwiners shear complement
  refine .andI ?_ ?_
  · ipra_mat_expr [h,y.andE₂]
  · ipra_mat_expr [matEq_symm h,y.andE₁]

theorem difference (p : Γ ⊢[PRAAx] idempotent P m)
    (pq : Γ ⊢[PRAAx] matEq (matMul P Q m m m) Q m m)
    (qp : Γ ⊢[PRAAx] matEq (matMul Q P m m m) P m m) :
    Γ ⊢[PRAAx] inRadical P (matSub Q P m m) m := by
  unfold idempotent at p
  unfold inRadical
  refine .andI ?_ ?_ <;> ipra_mat_expr [p,pq,qp]

/-- For any projector construction natural in intertwiners, the two
absorption equations follow by applying naturality to P and I − P. -/
theorem conjugacy (p : Γ ⊢[PRAAx] idempotent P m)
    (kp : Γ ⊢[PRAAx] commutes K P m) (lq : Γ ⊢[PRAAx] commutes L Q m)
    (maps : Γ ⊢[PRAAx] intertwiners K L P m)
    (pq : Γ ⊢[PRAAx] matEq (matMul P Q m m m) Q m m)
    (qp : Γ ⊢[PRAAx] matEq (matMul Q P m m m) P m m) :
    let Z := matSub Q P m m
    Γ ⊢[PRAAx] inRadical P Z m ⋏
      matEq (matMul (matMul (complement Z m) K m m m) (shear Z m) m m m) L m m := by
  intro Z
  let B := complement P m
  have z := difference p pq qp
  have kq : Γ ⊢[PRAAx] matEq (matMul K Q m m m) (matMul Q L m m m) m m :=
    ipra_chain matEq_trans [matMul_congr_right K m m m (matEq_symm pq),
      matMul_replace_left Q m kp,matMul_congr_left Q m m m (matEq_symm maps.andE₁),
      matMul_replace_right L m pq,lq]
  have sum : Γ ⊢[PRAAx] matEq (shear Z m) (matAdd B Q m m) m m := by
    dsimp only [Z,B,shear,complement]
    ipra_mat_expr
  have semi : Γ ⊢[PRAAx] matEq (matMul K (shear Z m) m m m) (matMul (shear Z m) L m m m) m m :=
    ipra_chain matEq_trans [matMul_congr_right K m m m sum, matMul_add_right K B Q m m m,
      matAdd_congr_matEq (matEq_symm maps.andE₂) kq,matEq_symm (matMul_add_left B Q L m m m),
      matMul_congr_left L m m m (matEq_symm sum)]
  exact .andI z (matEq_trans (matMul_replace_right _ m semi)
    (matMul_inverse_pair_left L m (shear_inverse z).andE₁))

#print axioms block
#print axioms product_zero
#print axioms shear_mul
#print axioms shear_inverse
#print axioms add_intertwiners
#print axioms shear_intertwiners
#print axioms difference
#print axioms conjugacy

end LeanProofs.IPRA.Analysis.RationalRadicalConjugacy

import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Extending a retraction by a block of independent columns

If W is a left inverse of the residual (I − A C) A J, the update
C + (J − C A J) W (I − A C) makes A J fixed, preserves every previously fixed
column and, when A C is idempotent, preserves idempotence and increases
the trace by the width of J. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (add_congr)
open RationalArithmetic (add)
open RationalBlockTriangular
  (matAdd subst_matAdd matAdd_congr_matEq matAdd_zero_left matAdd_zero_right zeroMat)
open RationalMatrixDistributivity (matMul_add_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors
  (matSub subst_matSub matTrace matTrace_congr_matEq matTrace_mul_cyclic matTrace_add matTrace_id)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A C J W P X Y m k h l : PTm n}

def extend (A C J W m k h : PTm n) :=
  let D := matSub (identityMat m) (matMul A C m k m) m m
  let X := matMul A J m k h
  matAdd C (matMul (matSub J (matMul C X k m h) k h) (matMul W D h m m) k h m) k m

ipra_subst extend [subst_matAdd,subst_matMul,subst_matSub,subst_identityMat]

theorem split (P X m h : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matMul P X m m h)
      (matMul (matSub (identityMat m) P m m) X m m h) m h) X m h := by
  ipra_mat_expr

theorem fixed_of_zero
    (z : Γ ⊢[PRAAx] matEq (matMul (matSub (identityMat m) P m m) X m m h) (zeroMat m h) m h) :
    Γ ⊢[PRAAx] matEq (matMul P X m m h) X m h :=
  matEq_trans (matEq_symm (matAdd_zero_right _ m h))
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ m h) (matEq_symm z)) (split P X m h))

theorem zero_of_fixed (old : Γ ⊢[PRAAx] matEq (matMul P X m m h) X m h) :
    Γ ⊢[PRAAx] matEq (matMul (matSub (identityMat m) P m m) X m m h) (zeroMat m h) m h := by
  ipra_mat_expr [old]

theorem extend_eq (A C J W m k h : PTm n) :
    let P := matMul A C m k m
    let D := matSub (identityMat m) P m m
    let X := matMul A J m k h
    let Z := matMul D X m m h
    Γ ⊢[PRAAx] matEq (matMul A (extend A C J W m k h) m k m)
      (matAdd P (matMul Z (matMul W D h m m) m h m) m m) m m := by
  intro P D X Z
  dsimp only [Z, D, X, P, extend]
  ipra_mat_expr

theorem extend_fixed (J W h : PTm n)
    (old : Γ ⊢[PRAAx] matEq (matMul (matMul A C m k m) Y m m l) Y m l) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A (extend A C J W m k h) m k m) Y m m l) Y m l := by
  unfold extend
  ipra_mat_expr [old]

theorem residual_fixed (X h : PTm n)
    (idem : Γ ⊢[PRAAx] matEq (matMul P P m m m) P m m) :
    let D := matSub (identityMat m) P m m
    let Z := matMul D X m m h
    Γ ⊢[PRAAx] matEq (matMul P Z m m h) (zeroMat m h) m h ⋏
      matEq (matMul D Z m m h) Z m h := by
  intro D Z
  dsimp only [Z, D]
  refine .andI ?_ ?_ <;> ipra_mat_expr [idem]

private theorem update_fixed {Z L P' : PTm n}
    (upd : Γ ⊢[PRAAx] matEq P' (matAdd P (matMul Z L m h m) m m) m m)
    (inv : Γ ⊢[PRAAx] matEq (matMul L X h m h) (identityMat h) h h) :
    Γ ⊢[PRAAx] matEq (matMul P' X m m h) (matAdd (matMul P X m m h) Z m h) m h := by
  ipra_mat_expr [upd, inv]

theorem extend_step
    (idem : Γ ⊢[PRAAx] matEq (matMul (matMul A C m k m) (matMul A C m k m) m m m)
      (matMul A C m k m) m m)
    (inv : Γ ⊢[PRAAx] matEq (matMul W (matMul (matSub (identityMat m) (matMul A C m k m) m m)
      (matMul A J m k h) m m h) h m h) (identityMat h) h h) :
    let P := matMul A C m k m
    let X := matMul A J m k h
    let P' := matMul A (extend A C J W m k h) m k m
    Γ ⊢[PRAAx] matEq (matMul P' X m m h) X m h ⋏ matEq (matMul P' P' m m m) P' m m ⋏
      matTrace P' m ≐ add (matTrace P m) (natCode h) := by
  intro P X P'
  let D := matSub (identityMat m) P m m
  let L := matMul W D h m m
  let Z := matMul D X m m h
  have upd := extend_eq (Γ := Γ) A C J W m k h
  have lx := matEq_trans (matMul_assoc W D X h m m h) inv
  have res := residual_fixed X h idem
  have lz := matEq_trans (matMul_replace_right W h res.andE₂) inv
  refine .andI (matEq_trans (update_fixed upd lx) (split P X m h)) (.andI ?_ ?_)
  · have z := matEq_trans (update_fixed upd lz)
      (matEq_trans (matAdd_congr_matEq res.andE₁ (matEq_refl Z m h)) (matAdd_zero_left Z m h))
    have keep := matMul_replace_left L m z
    exact matEq_trans (matMul_congr_right P' m m m upd)
      (matEq_trans (matMul_add_right P' P _ m m m)
        (matEq_trans (matAdd_congr_matEq (extend_fixed J W h idem) keep) (matEq_symm upd)))
  · have tr := (matTrace_mul_cyclic (Γ := Γ) Z L m h).eqTrans
      ((matTrace_congr_matEq lz).eqTrans (matTrace_id h))
    exact (matTrace_congr_matEq upd).eqTrans ((matTrace_add _ _ m).eqTrans (add_congr (.eqRefl _) tr))

#print axioms fixed_of_zero
#print axioms extend_fixed
#print axioms extend_step

end LeanProofs.IPRA.Analysis.RationalBlockRank

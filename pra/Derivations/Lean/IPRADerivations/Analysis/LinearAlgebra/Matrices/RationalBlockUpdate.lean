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
open RationalBlockTriangular (matAdd subst_matAdd matAdd_comm matAdd_congr_matEq
  matMul_zero_left matAdd_zero_left matAdd_zero_right matMul_zero_right zeroMat)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_left matMul_sub_right matSub_congr_matEq
  matSub_zero_right matSub_self matAdd_sub_cancel matTrace matTrace_congr_matEq matTrace_mul_cyclic matTrace_add matTrace_id)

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
  have diff := matEq_trans (matMul_sub_left (Γ := Γ) (identityMat m) P X m m h)
    (matSub_congr_matEq (matMul_id_left X m h) (matEq_refl _ m h))
  exact matEq_trans (matAdd_comm _ _ m h)
    (matEq_trans (matAdd_congr_matEq diff (matEq_refl _ m h)) (matAdd_sub_cancel X _ m h))

theorem fixed_of_zero
    (z : Γ ⊢[PRAAx] matEq (matMul (matSub (identityMat m) P m m) X m m h) (zeroMat m h) m h) :
    Γ ⊢[PRAAx] matEq (matMul P X m m h) X m h :=
  matEq_trans (matEq_symm (matAdd_zero_right _ m h))
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ m h) (matEq_symm z)) (split P X m h))

theorem zero_of_fixed (old : Γ ⊢[PRAAx] matEq (matMul P X m m h) X m h) :
    Γ ⊢[PRAAx] matEq (matMul (matSub (identityMat m) P m m) X m m h) (zeroMat m h) m h :=
  matEq_trans (matMul_sub_left (identityMat m) P X m m h)
    (matEq_trans (matSub_congr_matEq (matMul_id_left X m h) old) (matSub_self X m h))

theorem extend_eq (A C J W m k h : PTm n) :
    let P := matMul A C m k m
    let D := matSub (identityMat m) P m m
    let X := matMul A J m k h
    let Z := matMul D X m m h
    Γ ⊢[PRAAx] matEq (matMul A (extend A C J W m k h) m k m)
      (matAdd P (matMul Z (matMul W D h m m) m h m) m m) m m := by
  intro P D X Z
  have sub := matEq_trans (matMul_sub_right (Γ := Γ) A J (matMul C X k m h) m k h)
    (matSub_congr_matEq (matEq_symm (matMul_id_left X m h)) (matEq_symm (matMul_assoc A C X m k m h)))
  have diff := matEq_trans sub (matEq_symm (matMul_sub_left (identityMat m) P X m m h))
  refine matEq_trans (matMul_add_right A C _ m k m) (matAdd_congr_matEq (matEq_refl _ m m) ?_)
  exact matEq_trans (matEq_symm (matMul_assoc A _ _ m k h m)) (matMul_congr_left _ m h m diff)

theorem extend_fixed (J W h : PTm n)
    (old : Γ ⊢[PRAAx] matEq (matMul (matMul A C m k m) Y m m l) Y m l) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A (extend A C J W m k h) m k m) Y m m l) Y m l := by
  let D := matSub (identityMat m) (matMul A C m k m) m m
  let Z := matMul D (matMul A J m k h) m m h
  have vanish := matEq_trans (matMul_assoc W _ Y h m m l)
    (matEq_trans (matMul_congr_right W h m l (zero_of_fixed old)) (matMul_zero_right h m l W))
  have drop := matEq_trans (matMul_assoc Z _ Y m h m l)
    (matEq_trans (matMul_congr_right Z m h l vanish) (matMul_zero_right m h l Z))
  refine matEq_trans (matMul_congr_left Y m m l (extend_eq A C J W m k h))
    (matEq_trans (matMul_add_left _ _ Y m m l) ?_)
  exact matEq_trans (matAdd_congr_matEq old drop) (matAdd_zero_right Y m l)

theorem residual_fixed (X h : PTm n)
    (idem : Γ ⊢[PRAAx] matEq (matMul P P m m m) P m m) :
    let D := matSub (identityMat m) P m m
    let Z := matMul D X m m h
    Γ ⊢[PRAAx] matEq (matMul P Z m m h) (zeroMat m h) m h ⋏
      matEq (matMul D Z m m h) Z m h := by
  intro D Z
  have pd := matEq_trans (matMul_sub_right P (identityMat m) P m m m)
    (matEq_trans (matSub_congr_matEq (matMul_id_right P m m) idem) (matSub_self P m m))
  have pz := matEq_trans (matEq_symm (matMul_assoc P D X m m m h))
    (matEq_trans (matMul_congr_left X m m h pd) (matMul_zero_left m m h X))
  exact .andI pz (matEq_trans (matMul_sub_left (identityMat m) P Z m m h)
    (matEq_trans (matSub_congr_matEq (matMul_id_left Z m h) pz) (matSub_zero_right Z m h)))

private theorem update_fixed {Z L P' : PTm n}
    (upd : Γ ⊢[PRAAx] matEq P' (matAdd P (matMul Z L m h m) m m) m m)
    (inv : Γ ⊢[PRAAx] matEq (matMul L X h m h) (identityMat h) h h) :
    Γ ⊢[PRAAx] matEq (matMul P' X m m h) (matAdd (matMul P X m m h) Z m h) m h := by
  have fix := matEq_trans (matMul_assoc Z L X m h m h)
    (matEq_trans (matMul_congr_right Z m h h inv) (matMul_id_right Z m h))
  exact matEq_trans (matMul_congr_left X m m h upd)
    (matEq_trans (matMul_add_left _ _ X m m h) (matAdd_congr_matEq (matEq_refl _ m h) fix))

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
  have lz := matEq_trans (matMul_assoc W D Z h m m h)
    (matEq_trans (matMul_congr_right W h m h res.andE₂) inv)
  refine .andI (matEq_trans (update_fixed upd lx) (split P X m h)) (.andI ?_ ?_)
  · have z := matEq_trans (update_fixed upd lz)
      (matEq_trans (matAdd_congr_matEq res.andE₁ (matEq_refl Z m h)) (matAdd_zero_left Z m h))
    have keep := matEq_trans (matEq_symm (matMul_assoc P' Z L m m h m))
      (matMul_congr_left L m h m z)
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

import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockRank

/-! # Kernel projection and dimension from the block scan

The retraction C of A gives a projection I − C A onto the kernel.
Any independent family X spanning this projection has width equal
to its trace. The dimension calculation needs no ambient metric. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.ProjectiveVectorUnique (mul_of_add)
open GaussianRationalSyntheticBounds (natCode natCode_add)
open RationalAlgebra (add_congr)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_right)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_left matMul_sub_right
  matSub_congr_matEq matSub_zero_right matSub_self matAdd_sub_cancel matTrace matTrace_congr_matEq
  matTrace_mul_cyclic matTrace_add matTrace_id)
open RationalOrthogonalBasis (natCode_inj)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a A u v h L X S p : PTm n}

def projection (A u v h : PTm n) :=
  let C := fstT (scan A u v h v)
  matSub (identityMat (v*h)) (matMul C A (v*h) (u*h) (v*h)) (v*h) (v*h)

ipra_subst projection [subst_matSub,subst_identityMat,subst_matMul,subst_fstT,subst_scan]

theorem projection_zero (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) :
    Γ ⊢[PRAAx] matEq (matMul A (projection A u v h) (u*h) (v*h) (v*h))
      (zeroMat (u*h) (v*h)) (u*h) (v*h) := by
  have fix := fixes_all (invariant field ha (le_refl v)).andE₂.andE₁
  have eq := matEq_trans (matEq_symm (matMul_assoc A _ A (u*h) (v*h) (u*h) (v*h))) fix
  exact matEq_trans (matMul_sub_right A _ _ (u*h) (v*h) (v*h))
    (matEq_trans (matSub_congr_matEq (matMul_id_right A (u*h) (v*h)) eq) (matSub_self _ _ _))

theorem projection_fixed
    (kill : Γ ⊢[PRAAx] matEq (matMul A X (u*h) (v*h) p) (zeroMat (u*h) p) (u*h) p) :
    Γ ⊢[PRAAx] matEq (matMul (projection A u v h) X (v*h) (v*h) p) X (v*h) p := by
  let C := fstT (scan A u v h v)
  have z := matEq_trans (matMul_assoc C A X (v*h) (u*h) (v*h) p)
    (matEq_trans (matMul_congr_right C (v*h) (u*h) p kill) (matMul_zero_right _ _ _ _))
  exact matEq_trans (matMul_sub_left _ _ X (v*h) (v*h) p)
    (matEq_trans (matSub_congr_matEq (matMul_id_left X (v*h) p) z) (matSub_zero_right _ _ _))

theorem trace_of_span {P m : PTm n}
    (inv : Γ ⊢[PRAAx] matEq (matMul L X p m p) (identityMat p) p p)
    (fix : Γ ⊢[PRAAx] matEq (matMul P X m m p) X m p)
    (span : Γ ⊢[PRAAx] matEq (matMul X S m p m) P m m) :
    Γ ⊢[PRAAx] matTrace P m ≐ natCode p := by
  have recover := matEq_trans (matEq_symm (matMul_assoc X S X m p m p))
    (matEq_trans (matMul_congr_left X m m p span) fix)
  have sx := matEq_trans (matEq_symm (matMul_id_left (matMul S X p m p) p p))
    (matEq_trans (matMul_congr_left _ p p p (matEq_symm inv))
      (matEq_trans (matMul_assoc L X _ p m p p)
        (matEq_trans (matMul_congr_right L p m p recover) inv)))
  exact (matTrace_congr_matEq span).eqSymm.eqTrans ((matTrace_mul_cyclic X S m p).eqTrans
    ((matTrace_congr_matEq sx).eqTrans (matTrace_id p)))

theorem kernel_width (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (inv : Γ ⊢[PRAAx] matEq (matMul L X p (v*h) p) (identityMat p) p p)
    (kill : Γ ⊢[PRAAx] matEq (matMul A X (u*h) (v*h) p) (zeroMat (u*h) p) (u*h) p)
    (span : Γ ⊢[PRAAx] matEq (matMul X S (v*h) p (v*h)) (projection A u v h) (v*h) (v*h)) :
    Γ ⊢[PRAAx] p ≐ h*monus v (count A u v h) := by
  let C := fstT (scan A u v h v)
  let P := matMul C A (v*h) (u*h) (v*h)
  have ker := trace_of_span inv (projection_fixed kill) span
  have img := (matTrace_mul_cyclic C A (v*h) (u*h)).eqTrans
    (invariant field ha (le_refl v)).andE₂.andE₂.andE₂
  have sum := (matTrace_congr_matEq (matAdd_sub_cancel (Γ := Γ) (identityMat (v*h)) P (v*h) (v*h))).eqTrans
    (matTrace_id (v*h))
  have dim := natCode_inj (rationalEq_of_eq (sum.eqSymm.eqTrans ((matTrace_add _ P (v*h)).eqTrans
    ((add_congr ker img).eqTrans (natCode_add _ _)))))
  exact mul_of_add ((mul_comm h v).eqTrans (dim.eqTrans (add_comm _ _)))

theorem kernel_width_at {m b : PTm n} (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (rows : Γ ⊢[PRAAx] m ≐ u*h) (cols : Γ ⊢[PRAAx] b ≐ v*h)
    (inv : Γ ⊢[PRAAx] matEq (matMul L X p b p) (identityMat p) p p)
    (kill : Γ ⊢[PRAAx] matEq (matMul A X m b p) (zeroMat m p) m p)
    (span : Γ ⊢[PRAAx] matEq (matMul X S b p b) (projection A u v h) b b) :
    Γ ⊢[PRAAx] p ≐ h*monus v (count A u v h) := by
  ipra_rw [cols] at inv using [subst_matEq,subst_matMul]
  ipra_rw [rows,cols] at kill using [subst_matEq,subst_matMul,subst_zeroMat]
  ipra_rw [cols] at span using [subst_matEq,subst_matMul]
  exact kernel_width field ha inv kill span

#print axioms kernel_width_at
#print axioms projection_zero
#print axioms projection_fixed
#print axioms kernel_width

end LeanProofs.IPRA.Analysis.RationalBlockRank

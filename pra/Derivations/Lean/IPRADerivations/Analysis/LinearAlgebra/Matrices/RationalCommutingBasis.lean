import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSymmetricProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation

/-! # A commuting basis with a cyclic unit is a commutative algebra -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCommutingBasis

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalCyclicAction (commutes subst_commutes commute_mul commute_id)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol subst_stdCol matMul_stdCol colOfMat subst_colOfMat
  isCommRatAlg isAlgRightUnit subst_isAlgRightUnit algCoords subst_algCoords isAlgAssoc isAlgComm
  subst_isAlgComm regRep subst_regRep)
open RationalSymmetricProduct (symmetricAt regular_col)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E u h i j k A x : PTm n}

theorem unit_at (unit : Γ ⊢[PRAAx] isAlgRightUnit E u h) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (algCoords (entry E i) u h) (stdCol h i) h one := by
  ipra_elim unit at i with [hi] using [isAlgRightUnit,subst_matEq,subst_algCoords,subst_entry,subst_stdCol]

theorem commute_at (comm : Γ ⊢[PRAAx] isAlgComm E h)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] commutes (entry E i) (entry E j) h := by
  have row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      commutes (entry (Syn.shift E) (Syn.shift i)) (entry (Syn.shift E) (var 0)) (Syn.shift h)) := by
    ipra_elim comm at i with [hi] using [isAlgComm,commutes,subst_matEq,subst_matMul,subst_entry,
      RationalMatrixAlgebra.subst_up_shift]
  ipra_elim row at j with [hj] using [subst_commutes,subst_entry]

theorem swap_action {B : PTm n} (e : Γ ⊢[PRAAx] commutes A B h)
    (v : Γ ⊢[PRAAx] matEq (matMul B u h h one) x h one)
    {y : PTm n} (w : Γ ⊢[PRAAx] matEq (matMul A u h h one) y h one) :
    Γ ⊢[PRAAx] matEq (matMul A x h h one) (matMul B y h h one) h one :=
  matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm v))
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_congr_left u _ _ _ e)
        (matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matMul_congr_right _ _ _ _ w))))

theorem symmetric (unit : Γ ⊢[PRAAx] isAlgRightUnit E u h) (comm : Γ ⊢[PRAAx] isAlgComm E h)
    (hj : Γ ⊢[PRAAx] lt j h) : Γ ⊢[PRAAx] symmetricAt E h j := by
  unfold symmetricAt
  ipra_enter [hi] with [unit,comm,hj] using [subst_matEq,subst_colOfMat,subst_entry,
    subst_isAlgRightUnit,subst_isAlgComm]
  exact matEq_trans (matEq_symm (matMul_stdCol _ _ _ _ hj))
    (matEq_trans (swap_action (commute_at comm hi hj) (unit_at unit hj) (unit_at unit hi))
      (matMul_stdCol _ _ _ _ hi))

/-- A matrix commuting with the basis is determined by its value on the unit. -/
theorem regular_action (unit : Γ ⊢[PRAAx] isAlgRightUnit E u h) (comm : Γ ⊢[PRAAx] isAlgComm E h)
    (hk : Γ ⊢[PRAAx] lt k h) (e : Γ ⊢[PRAAx] commutes (entry E k) A h)
    (v : Γ ⊢[PRAAx] matEq (matMul A u h h one) x h one) :
    Γ ⊢[PRAAx] matEq (matMul (regRep E h x) (stdCol h k) h h one)
      (matMul A (stdCol h k) h h one) h one :=
  matEq_trans (matMul_stdCol _ _ _ _ hk) (matEq_trans (regular_col x (symmetric unit comm hk) hk)
    (swap_action e v (unit_at unit hk)))

theorem assoc_at (unit : Γ ⊢[PRAAx] isAlgRightUnit E u h) (comm : Γ ⊢[PRAAx] isAlgComm E h)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (matMul (entry E i) (entry E j) h h h)
      (regRep E h (colOfMat (entry E i) j h)) h h := by
  apply matEq_symm
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hk] with [hi,hj,unit,comm] using [subst_matEq,subst_matMul,subst_stdCol,subst_regRep,
    subst_entry,subst_colOfMat,subst_isAlgRightUnit,subst_isAlgComm]
  exact regular_action unit comm hk (commute_mul (commute_at comm hk hi) (commute_at comm hk hj))
    (matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans (matMul_congr_right _ _ _ _ (unit_at unit hj))
      (matMul_stdCol _ _ _ _ hj)))

theorem algebra (unit : Γ ⊢[PRAAx] isAlgRightUnit E u h) (comm : Γ ⊢[PRAAx] isAlgComm E h) :
    Γ ⊢[PRAAx] isCommRatAlg E u h := by
  refine .andI (.andI unit (.andI ?_ ?_)) comm
  · apply matEq_of_action
    unfold sameAction
    ipra_enter [hk] with [unit,comm] using [subst_matEq,subst_matMul,subst_regRep,subst_stdCol,
      subst_identityMat,subst_isAlgRightUnit,subst_isAlgComm]
    exact regular_action unit comm hk (commute_id _ _) (matMul_id_left _ _ one)
  · unfold isAlgAssoc
    ipra_enter [hi,hj] with [unit,comm] using [subst_matEq,subst_matMul,subst_regRep,subst_entry,
      subst_colOfMat,subst_isAlgRightUnit,subst_isAlgComm]
    exact assoc_at unit comm hi hj

#print axioms regular_action
#print axioms algebra

end LeanProofs.IPRA.Analysis.RationalCommutingBasis

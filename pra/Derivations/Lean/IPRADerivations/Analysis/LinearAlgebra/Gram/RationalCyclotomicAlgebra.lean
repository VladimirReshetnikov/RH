import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicRegular
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrderPairing

/-! # The commutative rational algebra with relation 1 + Xˢ + ⋯ + Xᵐˢ = 0 -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomic

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalMatrixAlgebra
open RationalMetricGraph (powerBasis powerRow)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol colOfMat subst_colOfMat
  isCommRatAlg isAlgRightUnit algCoords subst_algCoords isAlgAssoc isAlgComm
  regRep subst_regRep regRep_stdCol regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h s m i j : PTm n}

theorem basis_power (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    Γ ⊢[PRAAx] powerBasis (basis h s) h := by
  unfold powerBasis powerRow
  ipra_enter [hi,hj,low] with [hs,hm] using [subst_matEq,subst_colOfMat,subst_entry,subst_basis,subst_stdCol]
  ipra_scope [i,j] sh _
  ipra_rw [basis_at (sh s) hi] using [subst_matEq,subst_colOfMat]
  exact matEq_trans (shift_col _ hs hm hj) (below hs hm low)

theorem shift_zero (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    Γ ⊢[PRAAx] matEq (shiftMatrix h s zero) (identityMat h) h h := by
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hj] with [hs,hm] using [subst_matEq,subst_matMul,subst_stdCol,subst_shiftMatrix,subst_identityMat]
  ipra_scope j sh _
  refine matEq_trans (shift_basis zero hs hm hj) (matEq_trans ?_ (matEq_symm (matMul_id_left _ _ one)))
  ipra_rw [zero_add j] using [subst_matEq,subst_power]
  exact below hs hm hj

theorem shift_product (t u : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    Γ ⊢[PRAAx] matEq (matMul (shiftMatrix h s t) (shiftMatrix h s u) h h h)
      (shiftMatrix h s (t+u)) h h := by
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hj] with [hs,hm] using [subst_matEq,subst_matMul,subst_stdCol,subst_shiftMatrix]
  ipra_scope j sh _
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans
    (matMul_congr_right _ _ _ _ (shift_basis (sh u) hs hm hj)) (matEq_trans (shift_power (sh t) _ hs hm)
      (matEq_trans (matEq_of_eq ?_) (matEq_symm (shift_basis _ hs hm hj)))))
  ipra_rw [add_assoc (sh t) (sh u) j] using [subst_power]

theorem right_unit (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (algCoords (entry (basis h s) i) (stdCol h zero) h) (stdCol h i) h one := by
  have hh : Γ ⊢[PRAAx] lt zero h := lt_of_le_of_lt (zero_le _) hi
  ipra_rw [basis_at s hi] using [subst_matEq,subst_algCoords]
  refine matEq_trans (shift_basis i hs hm hh) ?_
  ipra_rw [add_zero i] using [subst_matEq,subst_power]
  exact below hs hm hi

theorem product (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (matMul (entry (basis h s) i) (entry (basis h s) j) h h h)
      (shiftMatrix h s (i+j)) h h := by
  ipra_rw [basis_at s hi,basis_at s hj] using [subst_matEq,subst_matMul]
  exact shift_product i j hs hm

theorem assoc (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (matMul (entry (basis h s) i) (entry (basis h s) j) h h h)
      (regRep (basis h s) h (colOfMat (entry (basis h s) i) j h)) h h := by
  refine matEq_trans (product hs hm hi hj) (matEq_symm ?_)
  ipra_rw [basis_at s hi] using [subst_matEq,subst_regRep,subst_colOfMat]
  exact matEq_trans (regRep_congr_matEq (shift_col i hs hm hj)) (regular_power _ hs hm)

theorem commute (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (matMul (entry (basis h s) i) (entry (basis h s) j) h h h)
      (matMul (entry (basis h s) j) (entry (basis h s) i) h h h) h h := by
  refine matEq_trans (product hs hm hi hj)
    (matEq_trans (matEq_of_eq ?_) (matEq_symm (product hs hm hj hi)))
  ipra_rw [add_comm i j] using [subst_shiftMatrix]

theorem algebra (hh : Γ ⊢[PRAAx] le one h) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    Γ ⊢[PRAAx] isCommRatAlg (basis h s) (stdCol h zero) h := by
  refine .andI (.andI ?_ (.andI ?_ ?_)) ?_
  · unfold isAlgRightUnit
    ipra_enter [hi] with [hs,hm] using [subst_matEq,subst_algCoords,subst_entry,subst_basis,subst_stdCol]
    exact right_unit hs hm hi
  · exact matEq_trans (regRep_stdCol _ _ zero hh)
      (matEq_trans (matEq_of_eq (basis_at s (i := zero) hh)) (shift_zero hs hm))
  · unfold isAlgAssoc
    ipra_enter [hi,hj] with [hs,hm] using [subst_matEq,subst_matMul,subst_entry,subst_basis,subst_regRep,
      subst_colOfMat]
    exact assoc hs hm hi hj
  · unfold isAlgComm
    ipra_enter [hi,hj] with [hs,hm] using [subst_matEq,subst_matMul,subst_entry,subst_basis]
    exact commute hs hm hi hj

#print axioms basis_power
#print axioms algebra

end LeanProofs.IPRA.Analysis.RationalCyclotomic

import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSymmetricProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicTables

/-! # Regular multiplication by every projected power -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomic

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat stdCol subst_stdCol matMul_stdCol
  regRep subst_regRep)
open RationalMatrixAlgebra
open RationalSymmetricProduct

variable {n : ℕ} {Γ : List (Fm PTm n)} {h s m i j : PTm n}

theorem shift_basis (t : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (matMul (shiftMatrix h s t) (stdCol h i) h h one) (power h s (t+i)) h one :=
  matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm (below hs hm hi))) (shift_power t i hs hm)

theorem shift_col (t : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (colOfMat (shiftMatrix h s t) i h) (power h s (t+i)) h one :=
  matEq_trans (matEq_symm (matMul_stdCol _ _ _ _ hi)) (shift_basis t hs hm hi)

theorem symmetry (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (hj : Γ ⊢[PRAAx] lt j h) : Γ ⊢[PRAAx] symmetricAt (basis h s) h j := by
  unfold symmetricAt
  ipra_enter [hi] with [hs,hm,hj] using [subst_matEq,subst_entry,subst_colOfMat,subst_basis]
  ipra_scope i sh _
  ipra_rw [basis_at (sh s) hi,basis_at (sh s) hj] using [subst_matEq,subst_colOfMat]
  refine matEq_trans (shift_col i hs hm hj)
    (matEq_trans (matEq_of_eq ?_) (matEq_symm (shift_col (sh j) hs hm hi)))
  ipra_rw [add_comm i (sh j)] using [subst_power]

theorem regular_power (t : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    Γ ⊢[PRAAx] matEq (regRep (basis h s) h (power h s t)) (shiftMatrix h s t) h h := by
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hj] with [hs,hm] using [subst_matEq,subst_matMul,subst_stdCol,subst_shiftMatrix,
    subst_regRep,subst_basis,subst_power]
  ipra_scope j sh _
  refine matEq_trans (matMul_stdCol _ _ _ _ hj) (matEq_trans (regular_col _ (symmetry hs hm hj) hj) ?_)
  ipra_rw [basis_at (sh s) hj] using [subst_matEq,subst_matMul]
  refine matEq_trans (shift_power j (sh t) hs hm)
    (matEq_trans (matEq_of_eq ?_) (matEq_symm (shift_basis (sh t) hs hm hj)))
  ipra_rw [add_comm j (sh t)] using [subst_power]

#print axioms shift_col
#print axioms regular_power

end LeanProofs.IPRA.Analysis.RationalCyclotomic

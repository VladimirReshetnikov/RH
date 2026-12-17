import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicComposition

/-! # The commutative rational algebra with relation Xʰ = −1 -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalMatrixAlgebra
open RationalMetricGraph (powerBasis powerRow)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol colOfMat subst_colOfMat
  isCommRatAlg isAlgRightUnit algCoords subst_algCoords isAlgAssoc isAlgComm
  regRep subst_regRep regRep_stdCol regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j h : PTm n}

theorem basis_power (h : PTm n) : Γ ⊢[PRAAx] powerBasis (basis h) h := by
  unfold powerBasis powerRow
  ipra_enter [hi,hj,low] using [subst_matEq,subst_colOfMat,subst_entry,subst_basis,subst_stdCol]
  ipra_rw [basis_at hi] using [subst_matEq,subst_colOfMat]
  exact matEq_trans (shift_col _ hj) (matEq_of_eq (below low))

theorem right_unit (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (algCoords (entry (basis h) i) (stdCol h zero) h) (stdCol h i) h one := by
  have hh : Γ ⊢[PRAAx] lt zero h := lt_of_le_of_lt (zero_le _) hi
  ipra_rw [basis_at hi] using [subst_matEq,subst_algCoords]
  refine matEq_trans (shift_basis i hh) (matEq_of_eq ?_)
  ipra_rw [add_zero i] using [subst_power]
  exact below hi

theorem product (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (matMul (entry (basis h) i) (entry (basis h) j) h h h)
      (shiftMatrix h (i+j)) h h := by
  ipra_rw [basis_at hi,basis_at hj] using [subst_matEq,subst_matMul]
  exact shift_product i hj

theorem assoc (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (matMul (entry (basis h) i) (entry (basis h) j) h h h)
      (regRep (basis h) h (colOfMat (entry (basis h) i) j h)) h h := by
  refine matEq_trans (product hi hj) (matEq_symm ?_)
  ipra_rw [basis_at hi] using [subst_matEq,subst_regRep,subst_colOfMat]
  exact matEq_trans (regRep_congr_matEq (shift_col i hj)) (regular_power (add_bound (le_of_lt hi) hj))

theorem commute (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (matMul (entry (basis h) i) (entry (basis h) j) h h h)
      (matMul (entry (basis h) j) (entry (basis h) i) h h h) h h := by
  refine matEq_trans (product hi hj) (matEq_trans (matEq_of_eq ?_) (matEq_symm (product hj hi)))
  ipra_rw [add_comm i j] using [subst_shiftMatrix]

theorem algebra (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] isCommRatAlg (basis h) (stdCol h zero) h := by
  refine .andI (.andI ?_ (.andI ?_ ?_)) ?_
  · unfold isAlgRightUnit
    ipra_enter [hi] using [subst_matEq,subst_algCoords,subst_entry,subst_basis,subst_stdCol]
    exact right_unit hi
  · exact matEq_trans (regRep_stdCol _ _ zero hh)
      (matEq_trans (matEq_of_eq (basis_at (i := zero) hh)) (shift_zero h))
  · unfold isAlgAssoc
    ipra_enter [hi,hj] using [subst_matEq,subst_matMul,subst_entry,subst_basis,subst_regRep,
      subst_colOfMat]
    exact assoc hi hj
  · unfold isAlgComm
    ipra_enter [hi,hj] using [subst_matEq,subst_matMul,subst_entry,subst_basis]
    exact commute hi hj

#print axioms basis_power
#print axioms algebra

end LeanProofs.IPRA.Analysis.RationalNegacyclic

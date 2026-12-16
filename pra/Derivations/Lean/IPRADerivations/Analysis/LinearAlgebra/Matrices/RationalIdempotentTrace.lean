import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedRange

/-! # Trace and splitting for idempotents without self-adjointness -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_add)
open RationalMatrixAlgebra
open RationalBlockTriangular (zeroMat matAdd matAdd_zero_right matAdd_congr_matEq)
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matMul_sub_right matSub_congr_matEq
  matSub_self matSub_zero_right matAdd_sub_cancel matTrace matTrace_add matTrace_id matTrace_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalOrthogonalBasis (natCode_inj)
open RationalDivision (rationalEq_of_eq)
open RationalAlgebra (add_congr)
open RationalLocalExceptional (matMul_add_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def idempotent (E m : PTm n) := matEq (matMul E E m m m) E m m
def complement (E m : PTm n) := matSub (identityMat m) E m m

ipra_subst idempotent
ipra_subst complement

theorem idempotent_trace (G E m : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] idempotent E m) :
    Γ ⊢[PRAAx] matTrace E m ≐ natCode (selectedRank G E m m) := by
  have eq := matMul_id_right (Γ := Γ) E m m
  exact (matTrace_congr_matEq eq).eqSymm.eqTrans (trace_of_retraction G E (identityMat m) m m
    sym piv (matEq_trans (matMul_congr_left E m m m eq) h))

theorem complement_killed {E m : PTm n} (h : Γ ⊢[PRAAx] idempotent E m) :
    Γ ⊢[PRAAx] matEq (matMul E (complement E m) m m m) (zeroMat m m) m m :=
  matEq_trans (matMul_sub_right _ _ _ _ _ _)
    (matEq_trans (matSub_congr_matEq (matMul_id_right E m m) h) (matSub_self _ _ _))

theorem complement_idempotent {E m : PTm n} (h : Γ ⊢[PRAAx] idempotent E m) :
    Γ ⊢[PRAAx] idempotent (complement E m) m :=
  matEq_trans (matMul_sub_left _ _ _ _ _ _)
    (matEq_trans (matSub_congr_matEq (matMul_id_left _ _ _) (complement_killed h)) (matSub_zero_right _ _ _))

theorem commute_complement {E F m : PTm n}
    (e : Γ ⊢[PRAAx] matEq (matMul E F m m m) (matMul F E m m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul E (complement F m) m m m) (matMul (complement F m) E m m m) m m := by
  refine matEq_trans (matMul_sub_right _ _ _ _ _ _) ?_
  refine matEq_trans ?_ (matEq_symm (matMul_sub_left _ _ _ _ _ _))
  exact matSub_congr_matEq (matEq_trans (matMul_id_right _ _ _) (matEq_symm (matMul_id_left _ _ _))) e

theorem product_idempotent {E F m : PTm n}
    (h : Γ ⊢[PRAAx] idempotent E m) (g : Γ ⊢[PRAAx] idempotent F m)
    (e : Γ ⊢[PRAAx] matEq (matMul E F m m m) (matMul F E m m m) m m) :
    Γ ⊢[PRAAx] idempotent (matMul E F m m m) m := by
  have eq := matEq_trans (matMul_congr_left F m m m (matEq_symm e))
    (matEq_trans (matMul_assoc E F F m m m m) (matMul_congr_right E m m m g))
  refine matEq_trans (matMul_assoc E F _ m m m m) ?_
  refine matEq_trans (matMul_congr_right E m m m (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) eq)) ?_
  exact matEq_trans (matEq_symm (matMul_assoc E E F m m m m)) (matMul_congr_left _ _ _ _ h)

theorem split_trace (E F m : PTm n) :
    Γ ⊢[PRAAx] RationalArithmetic.add (matTrace (matMul E (complement F m) m m m) m)
      (matTrace (matMul E F m m m) m) ≐ matTrace E m := by
  have mul := matEq_trans (matEq_symm (matMul_add_right (Γ := Γ) E (complement F m) F m m m))
    (matEq_trans (matMul_congr_right E m m m (matAdd_sub_cancel _ F m m)) (matMul_id_right _ _ _))
  exact (matTrace_add _ _ _).eqSymm.eqTrans (matTrace_congr_matEq mul)

#print axioms idempotent_trace
#print axioms product_idempotent

end LeanProofs.IPRA.Analysis.RationalIndependentColumns

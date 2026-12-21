import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedRange

/-! # Trace and splitting for idempotents without self-adjointness -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra
open RationalBlockTriangular (zeroMat)
open RationalMatrixTraceAndProjectors
  (idempotent_complement matSub matAdd_sub_cancel matTrace matTrace_add matTrace_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots)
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
  (idempotent_complement h).andE₂.andE₁

theorem complement_idempotent {E m : PTm n} (h : Γ ⊢[PRAAx] idempotent E m) :
    Γ ⊢[PRAAx] idempotent (complement E m) m :=
  (idempotent_complement h).andE₁

theorem commute_complement {E F m : PTm n}
    (e : Γ ⊢[PRAAx] matEq (matMul E F m m m) (matMul F E m m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul E (complement F m) m m m) (matMul (complement F m) E m m m) m m := by
  unfold complement
  ipra_mat_expr [e]

theorem product_idempotent {E F m : PTm n}
    (h : Γ ⊢[PRAAx] idempotent E m) (g : Γ ⊢[PRAAx] idempotent F m)
    (e : Γ ⊢[PRAAx] matEq (matMul E F m m m) (matMul F E m m m) m m) :
    Γ ⊢[PRAAx] idempotent (matMul E F m m m) m := by
  unfold idempotent at h g ⊢
  ipra_mat_mul [matEq_symm e, h, g]

theorem split_trace (E F m : PTm n) :
    Γ ⊢[PRAAx] RationalArithmetic.add (matTrace (matMul E (complement F m) m m m) m)
      (matTrace (matMul E F m m m) m) ≐ matTrace E m := by
  have mul := matEq_trans (matEq_symm (matMul_add_right (Γ := Γ) E (complement F m) F m m m))
    (matEq_trans (matMul_congr_right E m m m (matAdd_sub_cancel _ F m m)) (matMul_id_right _ _ _))
  exact (matTrace_add _ _ _).eqSymm.eqTrans (matTrace_congr_matEq mul)

#print axioms idempotent_trace
#print axioms product_idempotent

end LeanProofs.IPRA.Analysis.RationalIndependentColumns

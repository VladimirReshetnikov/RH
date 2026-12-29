import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantRestriction

/-! # Removing an invariant summand from a quotient

Represent a quotient by an idempotent Q. A projector R with image
inside this quotient cuts out the next subspace. If that subspace
is invariant under QK, the new quotient Q − RQ still carries K.
The trace drops by exactly the trace of R. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalQuotientRemoval

open_ipra
open RationalAlgebra (add_congr)
open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (idempotent complement complement_idempotent)
open RationalInvariantRestriction (singular_of_quotient_kernel)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel matTrace
  matTrace_add matTrace_congr_matEq matTrace_mul_cyclic)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q R K X V b k : PTm n}

def remove (Q R b : PTm n) := matSub Q (matMul R Q b b b) b b

ipra_subst remove [subst_matSub,subst_matMul]

theorem remove_idempotent (q : Γ ⊢[PRAAx] idempotent Q b) (r : Γ ⊢[PRAAx] idempotent R b)
    (qr : Γ ⊢[PRAAx] matEq (matMul Q R b b b) R b b) :
    Γ ⊢[PRAAx] idempotent (remove Q R b) b := by
  unfold idempotent at q r ⊢
  unfold remove
  ipra_mat_expr [q,r,qr]

theorem remove_stable
    (descend : Γ ⊢[PRAAx] matEq (matMul (matMul Q K b b b) Q b b b) (matMul Q K b b b) b b)
    (stable : let T := matMul Q K b b b
      Γ ⊢[PRAAx] matEq (matMul R (matMul T R b b b) b b b) (matMul T R b b b) b b) :
    let U := remove Q R b
    Γ ⊢[PRAAx] matEq (matMul (matMul U K b b b) U b b b) (matMul U K b b b) b b := by
  intro U
  unfold U remove
  ipra_mat_expr [descend,stable]

theorem remove_trace (qr : Γ ⊢[PRAAx] matEq (matMul Q R b b b) R b b) :
    Γ ⊢[PRAAx] RationalArithmetic.add (matTrace (remove Q R b) b) (matTrace R b) ≐ matTrace Q b := by
  have tr := (matTrace_mul_cyclic R Q b b (Γ := Γ)).eqTrans (matTrace_congr_matEq qr)
  exact (add_congr (.eqRefl _) tr.eqSymm).eqTrans
    ((matTrace_add _ _ _).eqSymm.eqTrans (matTrace_congr_matEq (matAdd_sub_cancel _ _ _ _)))

theorem singular (q : Γ ⊢[PRAAx] idempotent Q b)
    (descend : Γ ⊢[PRAAx] matEq (matMul (matMul Q X b b b) Q b b b) (matMul Q X b b b) b b)
    (seed : Γ ⊢[PRAAx] matEq (matMul Q V b b k) V b k)
    (live : Γ ⊢[PRAAx] neg (matEq V (zeroMat b k) b k))
    (ker : Γ ⊢[PRAAx] matEq (matMul (matMul Q X b b b) V b b k) (zeroMat b k) b k) :
    Γ ⊢[PRAAx] neg (nonzero (determinant X b)) := by
  refine singular_of_quotient_kernel (V := V) (k := k) (complement_idempotent q) ?_ ?_ ?_
  · unfold complement
    ipra_mat_expr [descend]
  · unfold complement
    ipra_mat_expr [ker]
  · ipra_enter [fixed] with [live,seed]
    refine live.impE (matEq_trans (matEq_symm fixed) ?_)
    unfold complement
    ipra_mat_expr [seed]

#print axioms remove_idempotent
#print axioms remove_stable
#print axioms remove_trace
#print axioms singular

end LeanProofs.IPRA.Analysis.RationalQuotientRemoval

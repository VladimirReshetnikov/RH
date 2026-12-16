import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearingProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftInverse

/-! # Local clearing through a saturated column embedding

For an integral matrix A reflecting integrality of products, the
same right clearing matrices work for B and AB. Consequently their
optimal local clearing costs agree. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalFullRankSolver (fullColumns leftInverse left_inverse)
open PolynomialBisection (zle_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem recover_left (A B m s k : PTm n)
    (rank : Γ ⊢[PRAAx] fullColumns A m s) :
    Γ ⊢[PRAAx] matEq (matMul (leftInverse A m s) (matMul A B m s k) s m k) B s k :=
  matEq_trans (matEq_symm (matMul_assoc _ A B s m s k))
    (matEq_trans (matMul_congr_left B s s k (left_inverse A m s rank)) (matMul_id_left B s k))

theorem cancel_full (A B C m s k : PTm n)
    (rank : Γ ⊢[PRAAx] fullColumns A m s)
    (eq : Γ ⊢[PRAAx] matEq (matMul A B m s k) (matMul A C m s k) m k) :
    Γ ⊢[PRAAx] matEq B C s k :=
  matEq_trans (matEq_symm (recover_left A B m s k rank))
    (matEq_trans (matMul_congr_right _ s m k eq) (recover_left A C m s k rank))

/-- The well-formedness condition excludes noncanonical scalar codes
with a removable factor of p in the stored denominator. -/
def saturated (p A m s k : PTm n) :=
  Fm.all (wellFormedRect (var 0) (Syn.shift s) (Syn.shift k) ⟶
    integralRect (Syn.shift p) (matMul (Syn.shift A) (var 0)
      (Syn.shift m) (Syn.shift s) (Syn.shift k)) (Syn.shift m) (Syn.shift k) ⟶
    integralRect (Syn.shift p) (var 0) (Syn.shift s) (Syn.shift k))

ipra_subst saturated [Syn.shift_subst,Syn.subst_shift]

theorem saturated_at {p A m s k B : PTm n} (sat : Γ ⊢[PRAAx] saturated p A m s k)
    (wf : Γ ⊢[PRAAx] wellFormedRect B s k)
    (int : Γ ⊢[PRAAx] integralRect p (matMul A B m s k) m k) :
    Γ ⊢[PRAAx] integralRect p B s k := by
  ipra_elim sat at B with [wf,int] using [saturated,subst_wellFormedRect,subst_integralRect,subst_matMul]

theorem saturated_cost (p A B m s k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (int : Γ ⊢[PRAAx] integralRect p A m s)
    (sat : Γ ⊢[PRAAx] saturated p A m s k) :
    Γ ⊢[PRAAx] clearCost p (matMul A B m s k) m k ≐ clearCost p B s k := by
  let Y := matMul A B m s k
  let C := colClearMat p Y m k
  have det := colClearMat_det_val p Y m k hp
  have cleared := integralRect_congr_matEq p _ _ m k hp (wellFormedRect_matMul A _ m s k)
    (matEq_symm (matMul_assoc A B C m s k k)) (colClearMat_clears p Y m k hp)
  have pre := saturated_at sat (wellFormedRect_matMul B C s k k) cleared
  have opt := colClearMat_optimal p B C s k hp (colClearMat_integral p Y m k hp) det.andE₁ pre
  exact le_antisymm (cost_integral_left p A B m s k hp int)
    (le_congr (add_zero _) (add_zero _) (zle_congr rfl (ZT.toZ_eq det.andE₂) opt))

#print axioms saturated_cost
#print axioms cancel_full

end LeanProofs.IPRA.Analysis.RationalLocalClearing

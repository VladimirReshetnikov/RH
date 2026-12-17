import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicIntegral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse

/-! # Local integrality of a cyclic difference product after a change of basis

Move the inverse through each difference and multiply the resulting
integral factors in order. Neither basis matrix has to be integral,
and the generators need not commute. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_congr_matEq matMul_sub_right)
open RationalFullRankSolver (fullColumns subst_fullColumns leftInverse subst_leftInverse left_inverse)
open RationalIndependentColumns (right_of_equal_width)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p F L T s t f i : PTm n}

def integralGauges (p F T s f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    let m := Syn.shift s
    let A := Syn.shift F
    integralRect (Syn.shift p)
      (matMul (matMul A (entry (Syn.shift T) (var 0)) m m m) (leftInverse A m m) m m m) m m)

ipra_subst integralGauges [Syn.shift_subst,Syn.subst_shift,subst_integralRect,subst_matMul,
  subst_entry,subst_leftInverse]

theorem gauge_at (h : Γ ⊢[PRAAx] integralGauges p F T s f) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] integralRect p (matMul (matMul F (entry T i) s s s) (leftInverse F s s) s s s) s s := by
  ipra_elim h at i with [hi] using [integralGauges,subst_integralRect,subst_matMul,
    subst_entry,subst_leftInverse]

/-- For any left inverse, (I − U)L = L(I − FUL). -/
theorem difference_gauge (U : PTm n)
    (inv : Γ ⊢[PRAAx] matEq (matMul L F s t s) (identityMat s) s s) :
    Γ ⊢[PRAAx] matEq (matMul (difference U s) L s s t)
      (matMul L (difference (matMul (matMul F U t s s) L t s t) t) s t t) s t := by
  have cancel := matEq_trans (matEq_symm (matMul_assoc L F U s t s s))
    (matEq_trans (matMul_congr_left U s s s inv) (matMul_id_left U s s))
  refine matEq_trans (diff_apply U L s t) (matEq_symm ?_)
  refine matEq_trans (matMul_sub_right _ _ _ _ _ _) (matSub_congr_matEq (matMul_id_right _ _ _) ?_)
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matMul_congr_left L s s t cancel)

theorem gauge_step {A P U b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] matEq (matMul L F s t s) (identityMat s) s s)
    (prev : Γ ⊢[PRAAx] integralRect p (matMul (matMul A P b s s) L b s t) b t)
    (next : Γ ⊢[PRAAx] integralRect p (matMul (matMul F U t s s) L t s t) t t) :
    Γ ⊢[PRAAx] integralRect p (matMul (matMul A (matMul P (difference U s) s s s) b s s) L b s t) b t := by
  refine integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) ?_
    (integralRect_matMul _ _ _ _ _ _ hp prev (difference_integral _ _ _ hp next))
  refine matEq_trans (matMul_congr_left L b s t (matEq_symm (matMul_assoc _ _ _ _ _ _ _))) ?_
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_
  exact matEq_trans (matMul_congr_right _ b s t (difference_gauge U inv))
    (matEq_symm (matMul_assoc _ _ _ _ _ _ _))

theorem gauge_product (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns F s s)
    (h : Γ ⊢[PRAAx] integralGauges p F T s f) :
    Γ ⊢[PRAAx] integralRect p (matMul (matMul F (product T s f) s s s) (leftInverse F s s) s s s) s s := by
  have inv := left_inverse _ _ _ rank
  ipra_binduct_upto f using [subst_integralRect,subst_matMul,subst_leftInverse,subst_product]
  · ipra_rw [product_zero] using [subst_integralRect,subst_matMul]
    exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
      (matEq_trans (matMul_congr_left _ s s s (matMul_id_right _ _ _))
        (right_of_equal_width (.eqRefl s) inv)) (integralRect_identityMat _ _ hp)
  · ipra_step [ih,hi] with [hp,inv,h] using [subst_prime,subst_matEq,subst_matMul,subst_identityMat,
      subst_leftInverse,subst_integralGauges,subst_integralRect,subst_product]
    ipra_rw [product_succ] using [subst_integralRect,subst_matMul]
    exact gauge_step hp inv ih (gauge_at h hi)

#print axioms gauge_product

end LeanProofs.IPRA.Analysis.RationalCyclicAction

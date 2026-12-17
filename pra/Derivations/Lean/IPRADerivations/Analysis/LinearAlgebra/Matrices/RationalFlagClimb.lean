import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSharedTailSystems
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagAgreement

/-! # Carry one pair of leading coefficients through a flag

The comparison at each intermediate position is independent of the
coefficients. A single starting pair with identity first coefficient
supplies every local image test, including the last one. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalMatrixAlgebra (identityMat subst_identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D d j h m t k : PTm n}

def comparisons (A B d j h t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶
    agreement (Syn.shift A) (Syn.shift B) (Syn.shift d)
      (Syn.shift j + var 0 * Syn.shift h) (Syn.shift h))

ipra_subst comparisons [Syn.shift_subst,Syn.subst_shift,subst_agreement]

theorem comparison_at (tests : Γ ⊢[PRAAx] comparisons A B d j h t)
    (hk : Γ ⊢[PRAAx] lt k t) :
    Γ ⊢[PRAAx] agreement A B d (j+k*h) h := by
  ipra_elim tests at k with [hk] using [comparisons,subst_agreement]

theorem comparisons_from (tests : Γ ⊢[PRAAx] comparisons A B d zero h t)
    (small : Γ ⊢[PRAAx] le j t) :
    Γ ⊢[PRAAx] comparisons A B d (j*h) h (monus t j) := by
  unfold comparisons
  ipra_enter [hi] with [tests,small] using [subst_agreement,subst_comparisons]
  ipra_scope i sh Δ shifting [t,j,h]
  have inside : Δ ⊢[PRAAx] lt (j'+i) t' :=
    le_congr (add_succ j' i) (eq_add_of_le small).eqSymm (add_le_add_left j' hi)
  have eq : Δ ⊢[PRAAx] j'*h'+i*h' ≐ zero+(j'+i)*h' := by ipra_ring
  ipra_rw [eq] using [subst_agreement]
  exact comparison_at tests inside

theorem climb (tests : Γ ⊢[PRAAx] comparisons A B d j h t)
    (start : Γ ⊢[PRAAx] occurs A B C D d j h m)
    (hk : Γ ⊢[PRAAx] le k t) :
    Γ ⊢[PRAAx] occurs A B C D d (j+k*h) h m := by
  ipra_binduct_upto k using [subst_occurs]
  · ipra_rw [zero_mul h,add_zero j] using [subst_occurs]
    exact start
  · ipra_step [ih,hi] with [tests,hk] using [subst_comparisons,subst_occurs]
    ipra_scope i sh Δ shifting [j,h]
    have w : Δ ⊢[PRAAx] j'+succ i*h' ≐ j'+i*h'+h' := by ipra_ring
    ipra_rw [w] using [subst_occurs]
    exact advance_occurrence (comparison_at tests (lt_of_lt_of_le hi hk)) ih

theorem steps_of_start (tests : Γ ⊢[PRAAx] comparisons A B d j h t)
    (start : Γ ⊢[PRAAx] occurs A B (identityMat h) D d j h h) :
    Γ ⊢[PRAAx] steps A B d j h (succ t) := by
  unfold steps
  ipra_enter [hi] with [tests,start] using
    [subst_solvable,subst_occurs,subst_comparisons,subst_identityMat]
  exact solvable_of_occurs (climb tests start (Order.le_of_lt_succ hi))

/-- Read the second coefficient from the initial solution. The same
coefficient then works on all subsequent blocks. -/
theorem steps_of_first (tests : Γ ⊢[PRAAx] comparisons A B d j h t)
    (first : Γ ⊢[PRAAx] solvable A B d j h (j+h)) :
    Γ ⊢[PRAAx] steps A B d j h (succ t) :=
  steps_of_start tests (occurs_of_columns (solve_last first))

#print axioms steps_of_first
#print axioms comparisons_from
#print axioms comparison_at
#print axioms climb
#print axioms steps_of_start

end LeanProofs.IPRA.Analysis.RationalTailSystem

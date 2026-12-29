import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCongruenceGain
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedNaturalScalar
import IPRADerivations.Core.Chain

/-! # Reducing sums and natural scalars of packed matrices

Reduction to a divisor preserves addition. A scalar matrix is a sum
of copies of the unit, so the same natural scalar works at both moduli. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p Q : PTm n}

theorem changeBase_add (m k A B : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hQ : Γ ⊢[PRAAx] le one Q) (h : Γ ⊢[PRAAx] dvd p Q) :
    Γ ⊢[PRAAx] changeBase Q p m k (add Q m k A B) ≐
      add p m k (changeBase Q p m k A) (changeBase Q p m k B) := by
  refine ext hp (changeBase_lt _ _ _ _ hp) (add_lt _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hQ,h] using [subst_changeBase,subst_entry,subst_add,dvd]
  exact ipra_chain [changeBase_at _ _ hp hi hj, rem_of_eq (add_at _ _ hQ hi hj),
    rem_rem_of_dvd h, GRH.rem_add_rems _ _ (Common.pos_of_one_le hp),
    ← rem_of_eq (congrAdd (changeBase_at _ _ hp hi hj) (changeBase_at _ _ hp hi hj)),
    ← add_at _ _ hp hi hj]

theorem changeBase_scalarMatrix (m a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hQ : Γ ⊢[PRAAx] le two Q) (h : Γ ⊢[PRAAx] dvd p Q) :
    Γ ⊢[PRAAx] changeBase Q p m m (scalarMatrix Q m a) ≐ scalarMatrix p m a := by
  ipra_induct a using [subst_changeBase,subst_scalarMatrix]
  · exact ipra_chain [changeBase_eq _ _ _ _ (scalarMatrix_zero _ _),
      changeBase_zero _ _ (le_trans Common.one_le_two hp) (le_trans Common.one_le_two hQ),
      ← scalarMatrix_zero _ _]
  ipra_step [ih] with [hp,hQ,h] using [subst_changeBase,subst_scalarMatrix,dvd]
  exact ipra_chain [changeBase_eq _ _ _ _ (scalarMatrix_succ _ _ _),
    changeBase_add _ _ _ _ (le_trans Common.one_le_two hp) (le_trans Common.one_le_two hQ) h,
    add_eq _ _ _ ih (changeBase_unit _ hp hQ), ← scalarMatrix_succ _ _ _]

#print axioms changeBase_add
#print axioms changeBase_scalarMatrix

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

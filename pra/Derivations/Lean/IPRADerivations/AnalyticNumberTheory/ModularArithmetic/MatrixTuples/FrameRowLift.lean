import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameRowShear
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReduction

/-! # Repacking coordinate lines and normalized rows

The distinguished entry of a normalized row is one, so changing the
modulus preserves normalization even without a divisibility assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p Q m i U : PTm n}

theorem changeBase_transpose (m k A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] changeBase Q p k m (transpose Q m k A) ≐
      transpose p m k (changeBase Q p m k A) := by
  refine ext hp (changeBase_lt _ _ _ _ hp) (transpose_lt _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hQ] using [subst_entry,subst_changeBase,subst_transpose]
  exact (changeBase_at _ _ hp hi hj).eqTrans ((rem_of_eq (transpose_at _ hQ hi hj)).eqTrans
    ((transpose_at _ hp hi hj).eqTrans (changeBase_at _ _ hp hj hi)).eqSymm)

theorem changeBase_basisColumn (m i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hQ : Γ ⊢[PRAAx] le two Q) :
    Γ ⊢[PRAAx] changeBase Q p m one (basisColumn Q m i one) ≐ basisColumn p m i one := by
  have h := le_trans Common.one_le_two hp
  refine ext h (changeBase_lt _ _ _ _ h) (basisColumn_lt _ _ _ h) ?_
  unfold agree sameColumn
  ipra_enter [hz,hj] with [hp,hQ,h] using [subst_entry,subst_changeBase,subst_basisColumn]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hz) (zero_le _)] using [subst_entry]
  refine (changeBase_at _ _ h hj (le_refl one)).eqTrans (Prf.eqTrans (rem_of_eq ?_)
    (rem_of_lt (Common.pos_of_two_le hp) (entry_lt _ _ _ _ h)))
  exact (basisColumn_at _ (le_trans Common.one_le_two hQ) hQ hj).eqTrans
    (basisColumn_at _ h hp hj).eqSymm

theorem changeBase_coordinateRow (m i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hQ : Γ ⊢[PRAAx] le two Q) :
    Γ ⊢[PRAAx] changeBase Q p one m (coordinateRow Q m i) ≐ coordinateRow p m i :=
  (changeBase_transpose m one (basisColumn Q m i one) (le_trans Common.one_le_two hp)
    (le_trans Common.one_le_two hQ)).eqTrans (transpose_eq p m one (changeBase_basisColumn m i hp hQ))

theorem lift_row_normalized (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (hi : Γ ⊢[PRAAx] lt i m)
    (hu : Γ ⊢[PRAAx] mul p one m one U (basisColumn p m i one) ≐ unit p one) :
    Γ ⊢[PRAAx] mul Q one m one (changeBase p Q one m U) (basisColumn Q m i one) ≐ unit Q one := by
  have e : Γ ⊢[PRAAx] entry p one U zero i ≐ one := by
    refine (mul_basis_one U hp (le_refl one) hi).eqSymm.eqTrans ?_
    ipra_rw [hu] using [subst_entry]
    exact (unit_at hp (le_refl one) (le_refl one)).eqTrans (eqb_of_eq (.eqRefl zero))
  exact basisColumn_retraction_of_entry hQ hi
    ((changeBase_at p U (le_trans Common.one_le_two hQ) (le_refl one) hi).eqTrans
      ((rem_of_eq e).eqTrans (rem_of_lt (Common.pos_of_two_le hQ) hQ)))

#print axioms changeBase_transpose
#print axioms changeBase_basisColumn
#print axioms changeBase_coordinateRow
#print axioms lift_row_normalized

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

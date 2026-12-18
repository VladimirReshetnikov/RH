import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCosetAlgebra
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanion

/-! # A rectangular affine equation with companion left factor -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k t D T Z A B V W i : PTm n}

/-- The corrected upper block obtained by translating on the two sides. -/
def twist (p k t D T Z A V : PTm n) :=
  sub p k t (add p k t (mul p k k t D A) Z) (mul p k t t V T)

ipra_subst twist [subst_sub,subst_add,subst_mul]

theorem twist_lt (k t D T Z A V : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (twist p k t D T Z A V) (size p k t) :=
  sub_lt _ _ _ _ hp

theorem twist_balance (k t D T Z A V : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] add p k t (mul p k k t D A) Z ≐
      add p k t (mul p k t t V T) (twist p k t D T Z A V) :=
  (add_sub_left _ hp (add_lt _ _ _ _ hp)).eqSymm

private theorem balance_row (k t D T Z A V : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] add p t one (row p k t (mul p k k t D A) i) (row p k t Z i) ≐
      add p t one (mul p t t one (transpose p t t T) (row p k t V i))
        (row p k t (twist p k t D T Z A V) i) := by
  refine (row_add _ _ _ hp hi).eqSymm.eqTrans ((row_eq _ _ _ _ (twist_balance _ _ _ T _ _ V hp)).eqTrans ?_)
  exact (row_add _ _ _ hp hi).eqTrans (add_eq _ _ _ (row_mul _ _ _ _ hp hi) (.eqRefl _))

theorem twist_row_step (hp : Γ ⊢[PRAAx] le one p) (c : Γ ⊢[PRAAx] companion p k D)
    (e : Γ ⊢[PRAAx] twist p k t D T Z A V ≐ twist p k t D T Z B W)
    (hi : Γ ⊢[PRAAx] lt (succ i) k) (h : Γ ⊢[PRAAx] row p k t V i ≐ row p k t W i) :
    Γ ⊢[PRAAx] row p k t A (succ i) ≐ row p k t B (succ i) := by
  refine (companion_shift_rect _ _ hp c hi).eqSymm.eqTrans
    (Prf.eqTrans ?_ (companion_shift_rect _ _ hp c hi))
  refine add_cancel (C := row p k t Z i) hp (column_size _ _ _ hp) (column_size _ _ _ hp) ?_
  exact (balance_row k t D T Z A V hp (le_of_lt hi)).eqTrans
    ((add_eq _ _ _ (mul_eq _ _ _ _ (.eqRefl _) h) (row_eq _ _ _ _ e)).eqTrans
      (balance_row k t D T Z B W hp (le_of_lt hi)).eqSymm)

#print axioms twist_balance
#print axioms twist_row_step

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

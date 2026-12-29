import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarEntry

/-! # Natural scalars depend only on their residue

Multiply by the identity on the left to read each scalar matrix
as a product. Congruence of the scalar then holds entrywise. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a b : PTm n}

theorem scalarMatrix_congr (m : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] rem a p ≐ rem b p) :
    Γ ⊢[PRAAx] scalarMatrix p m a ≐ scalarMatrix p m b := by
  have h := le_trans Common.one_le_two hp
  refine (unit_mul hp (scalarMatrix_lt m a h)).eqSymm.eqTrans
    (Prf.eqTrans ?_ (unit_mul hp (scalarMatrix_lt m b h)))
  refine ext h (mul_lt _ _ _ _ _ h) (mul_lt _ _ _ _ _ h) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,h,e] using [subst_entry,subst_mul,subst_unit,subst_scalarMatrix,rem]
  exact (mul_scalarMatrix_at _ hp (unit_lt _ h) hi hj).eqTrans
    ((Division.rem_mul_congr_all (.eqRefl _) e).eqTrans
      (mul_scalarMatrix_at _ hp (unit_lt _ h) hi hj).eqSymm)

theorem scalarMatrix_rem (m a : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] scalarMatrix p m a ≐ scalarMatrix p m (rem a p) :=
  scalarMatrix_congr m hp (Division.rem_idempotent (x := a) (Common.pos_of_two_le hp)).eqSymm

#print axioms scalarMatrix_congr
#print axioms scalarMatrix_rem

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

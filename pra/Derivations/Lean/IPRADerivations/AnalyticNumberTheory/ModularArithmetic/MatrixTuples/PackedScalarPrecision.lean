import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarEntry
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReduction

/-! # Equality after multiplication by a common denominator

For matrices modulo P = h q with h positive, multiplication by h
identifies precisely the matrices with equal reductions modulo q.
Neither factor needs to be prime or coprime to the other. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {P q h m t X Y i j : PTm n}

theorem scaled_entry (hp : Γ ⊢[PRAAx] le two P) (hq : Γ ⊢[PRAAx] le one q)
    (e : Γ ⊢[PRAAx] P ≐ h*q) (hx : Γ ⊢[PRAAx] lt X (size P m t))
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] entry P m (mul P m t t X (scalarMatrix P t h)) i j ≐
      h * entry q m (changeBase P q m t X) i j := by
  refine (mul_scalarMatrix_at h hp hx hi hj).eqTrans ?_
  refine Prf.eqTrans ?_ (congrMul (.eqRefl h) (changeBase_at P X hq hi hj).eqSymm)
  exact (congrAp2 remF (IPRA.mul_comm _ _) e).eqTrans (Division.rem_scale _ _ _)

private theorem equal_entry (p m i j : PTm n) (e : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] entry p m X i j ≐ entry p m Y i j := by
  ipra_rw [e] using [subst_entry]

theorem reduce_of_scalar_eq (hp : Γ ⊢[PRAAx] le two P) (hq : Γ ⊢[PRAAx] le one q)
    (hh : Γ ⊢[PRAAx] le one h) (e : Γ ⊢[PRAAx] P ≐ h*q)
    (hx : Γ ⊢[PRAAx] lt X (size P m t)) (hy : Γ ⊢[PRAAx] lt Y (size P m t))
    (a : Γ ⊢[PRAAx] mul P m t t X (scalarMatrix P t h) ≐ mul P m t t Y (scalarMatrix P t h)) :
    Γ ⊢[PRAAx] changeBase P q m t X ≐ changeBase P q m t Y := by
  refine ext hq (changeBase_lt _ _ _ _ hq) (changeBase_lt _ _ _ _ hq) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hq,hh,e,hx,hy,a] using
    [subst_entry,subst_changeBase,subst_size,subst_mul,subst_scalarMatrix]
  exact Common.mul_cancel_eq (Common.pos_of_one_le hh)
    ((scaled_entry hp hq e hx hi hj).eqSymm.eqTrans
      ((equal_entry _ _ _ _ a).eqTrans (scaled_entry hp hq e hy hi hj)))

theorem scalar_eq_of_reduce (hp : Γ ⊢[PRAAx] le two P) (hq : Γ ⊢[PRAAx] le one q)
    (e : Γ ⊢[PRAAx] P ≐ h*q)
    (hx : Γ ⊢[PRAAx] lt X (size P m t)) (hy : Γ ⊢[PRAAx] lt Y (size P m t))
    (a : Γ ⊢[PRAAx] changeBase P q m t X ≐ changeBase P q m t Y) :
    Γ ⊢[PRAAx] mul P m t t X (scalarMatrix P t h) ≐ mul P m t t Y (scalarMatrix P t h) := by
  have l := le_trans Common.one_le_two hp
  refine ext l (mul_lt _ _ _ _ _ l) (mul_lt _ _ _ _ _ l) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hq,e,hx,hy,a] using
    [subst_entry,subst_changeBase,subst_size,subst_mul,subst_scalarMatrix]
  exact (scaled_entry hp hq e hx hi hj).eqTrans
    ((congrMul (.eqRefl _) (equal_entry _ _ _ _ a)).eqTrans (scaled_entry hp hq e hy hi hj).eqSymm)

#print axioms scaled_entry
#print axioms reduce_of_scalar_eq
#print axioms scalar_eq_of_reduce

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

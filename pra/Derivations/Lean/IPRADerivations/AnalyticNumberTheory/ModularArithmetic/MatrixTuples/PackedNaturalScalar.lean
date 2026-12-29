import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSums
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranspose

/-! # Natural scalars on packed residue matrices

Sum h copies of the identity. A rectangular matrix intertwines the
scalar on its source with the scalar on its target. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t X : PTm n}

def scalarMatrix (p m h : PTm n) := matrixSum (var 1) p m m h (unit p m)

ipra_subst scalarMatrix [subst_matrixSum,subst_unit]

theorem scalarMatrix_zero (p m : PTm n) :
    Γ ⊢[PRAAx] scalarMatrix p m zero ≐ zero :=
  matrixSum_zero (var 1) p m m (unit p m)

theorem scalarMatrix_succ (p m h : PTm n) :
    Γ ⊢[PRAAx] scalarMatrix p m (succ h) ≐ add p m m (scalarMatrix p m h) (unit p m) := by
  simpa only [scalarMatrix,inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using
    matrixSum_succ (Γ := Γ) (var 1) p m m h (unit p m)

theorem scalarMatrix_lt (m h : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (scalarMatrix p m h) (size p m m) :=
  matrixSum_lt (var 1) m m h (unit p m) hp

theorem scalarMatrix_slide (h : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] lt X (size p m t)) :
    Γ ⊢[PRAAx] mul p m m t (scalarMatrix p m h) X ≐ mul p m t t X (scalarMatrix p t h) := by
  ipra_induct h using [subst_mul,subst_scalarMatrix]
  · have pos := le_trans Common.one_le_two hp
    ipra_rw [scalarMatrix_zero,scalarMatrix_zero] using [subst_mul]
    exact (zero_mul_matrix _ _ _ _ pos).eqTrans (mul_zero _ _ _ _ pos).eqSymm
  ipra_step [ih] with [hp,hx] using [subst_mul,subst_scalarMatrix,subst_size]
  have pos := le_trans Common.one_le_two hp
  ipra_rw [scalarMatrix_succ,scalarMatrix_succ] using [subst_mul]
  exact (add_mul _ _ _ _ _ _ pos).eqTrans
    ((add_eq _ _ _ ih ((unit_mul hp hx).eqTrans (mul_unit hp hx).eqSymm)).eqTrans
      (mul_add _ _ _ _ _ _ pos).eqSymm)

#print axioms scalarMatrix_zero
#print axioms scalarMatrix_succ
#print axioms scalarMatrix_lt
#print axioms scalarMatrix_slide

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

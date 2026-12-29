import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedNaturalScalar

/-! # Reading the entries of a rectangular matrix times a natural scalar -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t X i j : PTm n}

theorem mul_scalarMatrix_at (h : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] lt X (size p m t)) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] entry p m (mul p m t t X (scalarMatrix p t h)) i j ≐
      rem (entry p m X i j * h) p := by
  ipra_induct h using [subst_entry,subst_mul,subst_scalarMatrix,rem]
  · have u := le_trans Common.one_le_two hp
    ipra_rw [scalarMatrix_zero,mul_zero m t t X u,IPRA.mul_zero,rem_zero]
      using [subst_entry,subst_mul,rem]
    exact GRH.coef_zero_word u _
  ipra_step [ih] with [hp,hx,hi,hj] using [subst_entry,subst_mul,subst_scalarMatrix,subst_size,rem]
  have u := le_trans Common.one_le_two hp
  have pos := Common.pos_of_two_le hp
  ipra_rw [scalarMatrix_succ,mul_add _ _ _ _ _ _ u,mul_unit hp hx,mul_succ]
    using [subst_entry,subst_mul,subst_add,rem]
  exact (add_at _ _ u hi hj).eqTrans
    (GRH.rem_add_congr pos (GRH.rem_eq_of_eq_rem pos ih) (.eqRefl _))

#print axioms mul_scalarMatrix_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

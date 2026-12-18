import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisColumn
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSpliceNormalization

/-! # Reading the lower left entry after Krylov normalization -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d i j b V A B : PTm n}

theorem same_row_product (V : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (r : Γ ⊢[PRAAx] row p d d A i ≐ row p d d B j) :
    Γ ⊢[PRAAx] row p d one (mul p d d one A V) i ≐ row p d one (mul p d d one B V) j :=
  (row_mul _ _ _ _ hp hi).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) r).eqTrans (row_mul _ _ _ _ hp hj).eqSymm)

private theorem cyclic_initial (B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] lt V (size p d one))
    (v : Γ ⊢[PRAAx] entry p d V zero zero ≐ one) :
    Γ ⊢[PRAAx] entry p d (mul p d d one (cyclicRows p d B) V) zero zero ≐ one := by
  have u := le_trans Common.one_le_two hp
  have e := (same_row_product V u hd hd (cyclicRows_start B u hd)).eqTrans
    (row_eq _ _ _ _ (unit_mul hp hv))
  exact (same_row_entry u hd hd (le_refl one) e).eqTrans v

private theorem cyclic_later (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt (succ i) d) (hb : Γ ⊢[PRAAx] lt b p)
    (h : Γ ⊢[PRAAx] mul p d d one (mul p d d d (cyclicRows p d B) B) V ≐
      basisColumn p d (pred d) b) :
    Γ ⊢[PRAAx] entry p d (mul p d d one (cyclicRows p d B) V) (succ i) zero ≐ zero := by
  have e := (same_row_product V hp hi (le_of_lt hi) (cyclicRows_step B hp hi)).eqTrans
    (row_eq _ _ _ _ h)
  have r := Common.pos_of_one_le (le_trans (Common.one_le_succ _) (le_of_lt hi))
  have k : Γ ⊢[PRAAx] lt i (pred d) := Order.le_of_lt_succ (lt_congr (.eqRefl _) r hi)
  exact (same_row_entry hp hi (le_of_lt hi) (le_refl one) e).eqTrans
    (basisColumn_other hp hb (le_of_lt hi) (.impI ((Common.ne_of_lt k).wk.impE Prf.hyp0.eqSymm)))

theorem cyclic_column (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] lt V (size p d one))
    (v : Γ ⊢[PRAAx] entry p d V zero zero ≐ one) (hb : Γ ⊢[PRAAx] lt b p)
    (h : Γ ⊢[PRAAx] mul p d d one (mul p d d d (cyclicRows p d B) B) V ≐
      basisColumn p d (pred d) b) :
    Γ ⊢[PRAAx] mul p d d one (cyclicRows p d B) V ≐ basisColumn p d zero one := by
  have u := le_trans Common.one_le_two hp
  refine ext u (mul_lt _ _ _ _ _ u) (basisColumn_lt _ _ _ u) ?_
  unfold agree sameColumn
  ipra_enter [hz,hi] with [hp,u,hd,hv,v,hb,h] using
    [subst_entry,subst_basisColumn,subst_size,subst_mul,subst_cyclicRows]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hz) (zero_le _)] using [subst_entry]
  ipra_cases (eq_or_ne (var 0) zero) as [z,nz] with [hp,u,hd,hv,v,hb,h,hi]
  · ipra_rw [z] using [subst_entry]
    exact (cyclic_initial _ hp hd hv v).eqTrans (basisColumn_self u hp hd).eqSymm
  have e := Common.pos_of_one_le (OrderTactics.one_le_of_ne_zero nz)
  refine Prf.eqTrans ?_ (basisColumn_other u hp hi (.impI (nz.wk.impE Prf.hyp0.eqSymm))).eqSymm
  ipra_rw [e] using [subst_entry]
  exact cyclic_later u (lt_congr e (.eqRefl _) hi) hb h

/-- A vector starting with one and mapping to a multiple of the last
basis vector determines the first column of the normalized matrix. -/
theorem normalized_corner (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] lt V (size p d one))
    (v : Γ ⊢[PRAAx] entry p d V zero zero ≐ one) (hb : Γ ⊢[PRAAx] lt b p)
    (w : Γ ⊢[PRAAx] hessenberg p d B)
    (h : Γ ⊢[PRAAx] mul p d d one B V ≐ basisColumn p d (pred d) b) :
    Γ ⊢[PRAAx] entry p d (normalized p d B) (pred d) zero ≐ b := by
  have u := le_trans Common.one_le_two hp
  have r := Common.pred_lt (Common.pos_of_one_le hd)
  have a := (frameInverse_spec (cyclicRows_frame hp w)).andE₂
  have e := (mul_assoc _ _ _ _ _ _ _ u).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) h).eqTrans
    (unitLower_basis_last u hd hb (cyclicRows_lower hp w)))
  have g := cyclic_column hp hd hv v hb e
  have m : Γ ⊢[PRAAx] mul p d d one (normalized p d B) (basisColumn p d zero one) ≐
      basisColumn p d (pred d) b :=
    (mul_eq _ _ _ _ (.eqRefl _) g.eqSymm).eqTrans ((mul_assoc _ _ _ _ _ _ _ u).eqSymm.eqTrans
      ((mul_eq _ _ _ _ (conjugate_mul _ hp a) (.eqRefl _)).eqTrans e))
  refine (mul_basis_one _ hp r hd).eqSymm.eqTrans ?_
  ipra_rw [m] using [subst_entry]
  exact basisColumn_self u hb r

#print axioms normalized_corner

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

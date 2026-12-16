import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Foundations.GridProduct

/-! # Cleared upper bounds on products of grid weights -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Foundations.Grid

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {m f x c : PTm n}

variable {W U V A : PTm 2} {z : PTm n}

def costs (W U V A : PTm 2) (f m x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    le (inst2 V (var 0) (Syn.shift z)*ap2 (sumF W) (Syn.shift m) (pairT (var 0) (Syn.shift x)))
      (inst2 A (var 0) (Syn.shift z)*inst2 U (var 0) (Syn.shift z)))

ipra_subst costs [Syn.shift_subst,Syn.subst_shift]

private theorem combine {a b c d u v w t : PTm n}
    (h : Γ ⊢[PRAAx] le (a*b) (c*d)) (p : Γ ⊢[PRAAx] le (u*v) (w*t)) :
    Γ ⊢[PRAAx] le (a*u*(b*v)) (c*w*(d*t)) :=
  le_congr (by ipra_ring) (by ipra_ring) (Common.mul_le_mul h p)

theorem total_bound (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] costs W U V A f m x z) :
    Γ ⊢[PRAAx] le (ap2 (prodF V) f z*ap2 (sumF (weight W)) (pw m f) (pairT f (pairT m x)))
      (ap2 (prodF A) f z*ap2 (prodF U) f z) := by
  ipra_rw [sum_product W _ _ hm]
  ipra_binduct_upto f
  · ipra_rw* [prod_zero]
    exact le_refl _
  · ipra_step [ih,hi]
    ipra_rw [SumTactics.prod_succ' (totals W),totals_at,prod_succ V,prod_succ A,prod_succ U]
    exact combine ih (h.allOpen.wk2.impE hi)

#print axioms total_bound

end LeanProofs.IPRA.Foundations.Grid

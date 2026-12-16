import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Foundations.RectangularProduct

/-! # Factoring a sum along one coordinate of a finite grid -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.Grid

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CrtProductSum (rectangular_body_at sum_flat_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F G H : PTm 2} {N m x y z : PTm n}

theorem step (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (N*m)) ⟶
      inst2 F (var 0) (Syn.shift z) ≐ inst2 G (rem (var 0) (Syn.shift m)) (Syn.shift x) *
        inst2 H (quo (var 0) (Syn.shift m)) (Syn.shift y))) :
    Γ ⊢[PRAAx] ap2 (sumF F) (N*m) z ≐ ap2 (sumF G) m x * ap2 (sumF H) N y := by
  refine Prf.eqTrans ?_ (sum_flat_product G H m N x y (Common.pos_of_one_le hm))
  apply sum_congr_bounded
  ipra_enter [hi]
  simp only [Syn.shift,PTm.subst_mul] at h
  refine (h.allOpen.wk.impE hi).eqTrans (Prf.eqSymm ?_)
  exact (BlockSum.flat_at _ _ _ _).eqTrans (rectangular_body_at G H _ _ _ _)

#print axioms step

end LeanProofs.IPRA.Foundations.Grid

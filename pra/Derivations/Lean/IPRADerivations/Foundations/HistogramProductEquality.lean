import IPRADerivations.Foundations.HistogramProduct

/-! # Exact products of ratios along a bounded map

A common multiplicity suffices on rows where the numerator and denominator
differ. The cleared identity also covers zero factors and empty fibers. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Foundations.NaturalHistogram

open_ipra
open FamilyComposition (mapFamily)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem accumulate_eq {P Q A B p q a b d : PTm n}
    (h : Γ ⊢[PRAAx] P * pw B d ≐ Q * pw A d)
    (row : Γ ⊢[PRAAx] p * pw b d ≐ q * pw a d) :
    Γ ⊢[PRAAx] P * p * pw (B*b) d ≐ Q * q * pw (A*a) d := by
  ipra_rw [pw_mul_bases B b d,pw_mul_bases A a d]
  refine Prf.eqTrans ?_ ((congrMul h row).eqTrans ?_) <;> ipra_ring

theorem product_ratio_eq_of_counts (A B g : PTm 2) (N J x y d : PTm n)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      lt (inst2 g (var 0) (Syn.shift y)) (Syn.shift N)))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      pw (inst2 A (var 0) (Syn.shift x)) (count g (Syn.shift J) (Syn.shift y) (var 0)) *
        pw (inst2 B (var 0) (Syn.shift x)) (Syn.shift d) ≐
      pw (inst2 B (var 0) (Syn.shift x)) (count g (Syn.shift J) (Syn.shift y) (var 0)) *
        pw (inst2 A (var 0) (Syn.shift x)) (Syn.shift d))) :
    Γ ⊢[PRAAx]
      ap2 (prodF (mapFamily A g)) J (pairT x y) * pw (ap2 (prodF B) N x) d ≐
      ap2 (prodF (mapFamily B g)) J (pairT x y) * pw (ap2 (prodF A) N x) d := by
  ipra_rw [product_count A g N J x y fit,product_count B g N J x y fit]
  ipra_induct_upto N using [subst_ap3,subst_pairT,pw]
  · ipra_rw* [prod2_zero,prod_zero]
  · ipra_step [ih,hi] using [subst_ap3,subst_pairT,pw]
    ipra_rw* [prod2_succ,prod_succ'] using [pw]
    apply accumulate_eq ih
    ipra_rw [grouped_at A g _ _ _ _,grouped_at B g _ _ _ _]
    exact rows.allOpen.wk2.impE hi

#print axioms product_ratio_eq_of_counts

end LeanProofs.IPRA.Foundations.NaturalHistogram

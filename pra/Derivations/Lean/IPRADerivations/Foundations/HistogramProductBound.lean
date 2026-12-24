import IPRADerivations.Foundations.HistogramProduct

/-! # Bounding a product of ratios with repeated factors

For factors A(i)/B(i) ≥ 1, evaluating each factor at most d times
gives a product no larger than the d-th power of the full product.
The cleared inequality allows zeros on either side. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Foundations.NaturalHistogram

open_ipra
open FamilyComposition (mapFamily)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ratio_power {a b k d : PTm n} (order : Γ ⊢[PRAAx] le b a)
    (cap : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] le (pw a k * pw b d) (pw b k * pw a d) := by
  ipra_rw [eq_add_of_le cap,pw_add b,pw_add a]
  exact le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_left (pw a k * pw b k) (pw_le_pw (monus d k) order))

private theorem accumulate {P Q A B p q a b d : PTm n}
    (h : Γ ⊢[PRAAx] le (P * pw B d) (Q * pw A d))
    (row : Γ ⊢[PRAAx] le (p * pw b d) (q * pw a d)) :
    Γ ⊢[PRAAx] le (P * p * pw (B*b) d) (Q * q * pw (A*a) d) := by
  ipra_rw [pw_mul_bases B b d,pw_mul_bases A a d]
  exact le_congr (by ipra_ring) (by ipra_ring) (Common.mul_le_mul h row)

theorem product_ratio_le_of_count_le (A B g : PTm 2) (N J x y d : PTm n)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      lt (inst2 g (var 0) (Syn.shift y)) (Syn.shift N)))
    (cap : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (count g (Syn.shift J) (Syn.shift y) (var 0)) (Syn.shift d)))
    (ordered : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 B (var 0) (Syn.shift x)) (inst2 A (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le
      (ap2 (prodF (mapFamily A g)) J (pairT x y) * pw (ap2 (prodF B) N x) d)
      (ap2 (prodF (mapFamily B g)) J (pairT x y) * pw (ap2 (prodF A) N x) d) := by
  refine le_congr (congrMul (product_count A g N J x y fit).eqSymm (.eqRefl _))
    (congrMul (product_count B g N J x y fit).eqSymm (.eqRefl _)) ?_
  ipra_induct_upto N using [subst_ap3,subst_pairT,pw]
  · ipra_rw* [prod2_zero,prod_zero]
    exact le_refl _
  · ipra_step [ih,hi] using [subst_ap3,subst_pairT,pw]
    ipra_rw* [prod2_succ,prod_succ'] using [pw]
    apply accumulate ih
    exact le_congr (congrMul (grouped_at A g _ _ _ _).eqSymm (.eqRefl _))
      (congrMul (grouped_at B g _ _ _ _).eqSymm (.eqRefl _))
      (ratio_power (ordered.allOpen.wk2.impE hi) (cap.allOpen.wk2.impE hi))

theorem product_le_of_count_le (A B g : PTm 2) (N J x y d R : PTm n)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      lt (inst2 g (var 0) (Syn.shift y)) (Syn.shift N)))
    (cap : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (count g (Syn.shift J) (Syn.shift y) (var 0)) (Syn.shift d)))
    (ordered : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 B (var 0) (Syn.shift x)) (inst2 A (var 0) (Syn.shift x))))
    (pos : Γ ⊢[PRAAx] le one (ap2 (prodF B) N x))
    (full : Γ ⊢[PRAAx] le (ap2 (prodF A) N x) (R * ap2 (prodF B) N x)) :
    Γ ⊢[PRAAx] le (ap2 (prodF (mapFamily A g)) J (pairT x y))
      (pw R d * ap2 (prodF (mapFamily B g)) J (pairT x y)) := by
  have h := product_ratio_le_of_count_le A B g N J x y d fit cap ordered
  have power := le_congr (.eqRefl _) (pw_mul_bases _ _ _) (pw_le_pw d full)
  apply Common.mul_cancel_le (pw_one_le pos d)
  exact le_congr (mul_comm _ _) (by ipra_ring) (le_trans h (mul_le_mul_left _ power))

#print axioms product_le_of_count_le
#print axioms ratio_power
#print axioms product_ratio_le_of_count_le

end LeanProofs.IPRA.Foundations.NaturalHistogram

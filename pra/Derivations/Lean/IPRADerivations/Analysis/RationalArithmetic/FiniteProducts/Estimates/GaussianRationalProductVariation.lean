import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianChangedLevelError
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import IPRADerivations.Core.InductTactics

/-! # Variation of a product of Gaussian rationals

For two lists with entries in the disk of radius R, changing each
entry by at most P/Q changes the product of N entries by at most
N R^(N-1) P/Q. The same recurrence covers the empty product and R = 0. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianChangedLevelError (product_error_same)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (bounded distanceBounded subst_bounded subst_distanceBounded)
open GaussianRationalPowerDifference (budget subst_budget budget_zero budget_step distance_refl_zero)
open GaussianRationalReciprocal (bound_congr qone_bounded bounded_product_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_distance (f g : PTm 2) (N x y R P Q : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      bounded (inst2 f (var 0) (Syn.shift x)) (Syn.shift R) one ⋏
      bounded (inst2 g (var 0) (Syn.shift y)) (Syn.shift R) one ⋏
      distanceBounded (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))
        (Syn.shift P) (Syn.shift Q))) :
    Γ ⊢[PRAAx] distanceBounded (qprod f N x) (qprod g N y) (budget R P N) Q := by
  suffices both : Γ ⊢[PRAAx] bounded (qprod g N y) (pw R N) one ⋏
      distanceBounded (qprod f N x) (qprod g N y) (budget R P N) Q from both.andE₂
  ipra_induct_upto N (⟨le_QF _ _,le_QF _ _⟩)
    using [subst_bounded,subst_distanceBounded,subst_qprod,subst_budget]
  · exact .andI (bound_congr (product_zero _ _).eqSymm (pw_zero _).eqSymm (.eqRefl _) qone_bounded)
      (distance_congr (product_zero _ _).eqSymm (product_zero _ _).eqSymm (budget_zero _ _).eqSymm
        (.eqRefl _) (distance_refl_zero _ _ hq))
  · ipra_step [ih,hi] with [hq] using [subst_bounded,subst_distanceBounded,subst_qprod,subst_budget]
    have row := rows.allOpen.wk.wk.impE hi
    exact .andI (bound_congr (product_succ _ _ _).eqSymm (pw_succ _ _).eqSymm (.eqRefl _)
      (bounded_product_one ih.andE₁ row.andE₂.andE₁))
      (distance_congr (product_succ _ _ _).eqSymm (product_succ _ _ _).eqSymm (budget_step _ _ _)
        (.eqRefl _) (product_error_same _ _ _ _ _ _ _ _ _ hq ih.andE₂ row.andE₂.andE₂ row.andE₁ ih.andE₁))

#print axioms product_distance

end LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct

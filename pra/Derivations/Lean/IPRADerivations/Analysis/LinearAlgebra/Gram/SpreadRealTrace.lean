import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRealComparison
import IPRADerivations.Foundations.SignedSums
import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Core.LogicTactics

/-! Read just the real part of a Gaussian sum at a common positive
scale. A positive difference then gives a signed integer inequality
on the corresponding numerators. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRealTrace

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (scalar_congr scalar_add_same zero_represents)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRootAlgebra (re_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export GaussianRealComparison (reads subst_reads change_read compare)

theorem accumulate (t : PTm 2) (a : ZB) (N x y D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      reads (inst2 t (var 0) (Syn.shift x)) (a.val (var 0) (Syn.shift y)) (Syn.shift D))) :
    Γ ⊢[PRAAx] reads (sum t N x) (a.sum N y) D := by
  ipra_binduct_upto N using [subst_reads,subst_sum,ZB.sum,ZT.subst]
  · refine scalar_congr (congrFst (GaussianRationalFiniteSum.sum_zero _ _).eqSymm) ?_ (.eqRefl _)
      (zero_represents D).andE₁
    exact ZT.derive ((re_zero (Γ := Γ)).trans (ZB.toZ_sum_zero a y).symm)
  · ipra_step [ih,hj] with [hd] using [subst_reads,subst_sum,ZB.sum,ZT.subst]
    refine scalar_congr ((fst_pair _ _).eqSymm.eqTrans
      (congrFst (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm)) ?_ (.eqRefl _)
      (scalar_add_same _ _ _ _ _ hd ih (h.allOpen.wk2.impE hj))
    apply ZT.derive
    rw [ZT.toZ_add]
    exact (ZB.toZ_sum_succ a (var 0) (Syn.shift y)).symm

#print axioms accumulate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRealTrace

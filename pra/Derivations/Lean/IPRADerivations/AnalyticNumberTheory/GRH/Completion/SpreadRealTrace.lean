import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectionDifference
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadGaussianFold
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper

/-! Read just the real part of a Gaussian sum at a common positive
scale. A positive difference then gives a signed integer inequality
on the corresponding numerators. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRealTrace

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (scalar_congr scalar_add_same zero_represents)
open GaussianRationalMetric (qsub)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianPositiveRealArithmetic (positive)
open GaussianRootAlgebra (re_zero)
open PolynomialBisection (zle_scale_cancel)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reads (q : PTm n) (a : ZT n) (D : PTm n) := RationalArithmetic.represents (fstT q) a D

ipra_subst reads [RationalArithmetic.subst_represents]

theorem change_read {q r D : PTm n} {a b : ZT n}
    (e : Γ ⊢[PRAAx] q ≐ r) (v : ZT.toZ Γ a = ZT.toZ Γ b)
    (h : Γ ⊢[PRAAx] reads q a D) : Γ ⊢[PRAAx] reads r b D :=
  scalar_congr (congrFst e) (ZT.derive v) (.eqRefl _) h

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

theorem compare (q r D : PTm n) (a b : ZT n) (hd : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] reads q a D) (hb : Γ ⊢[PRAAx] reads r b D)
    (h : Γ ⊢[PRAAx] positive (qsub q r)) :
    Γ ⊢[PRAAx] zle b a := by
  let c := fstT (qsub q r)
  have neg : Γ ⊢[PRAAx] reads (GaussianRationalMetric.qnegative r) (-b) D :=
    scalar_congr (fst_pair _ _).eqSymm (ZT.derive rfl) (.eqRefl _)
      (RationalRepresentations.represents_negative _ _ _ hb)
  have value : Γ ⊢[PRAAx] RationalArithmetic.represents c (a + -b) D :=
    scalar_congr (fst_pair _ _).eqSymm (ZT.derive rfl) (.eqRefl _) (scalar_add_same _ _ _ _ _ hd ha neg)
  have sign : Γ ⊢[PRAAx] le (numeratorOf c).neg (numeratorOf c).pos := h.andE₂
  have e := ZT.toZ_eq value
  apply zle_scale_cancel (RationalArgmin.denominator_positive c)
  apply zle_of_toZ (monus (numeratorOf c).pos (numeratorOf c).neg*D)
  have p := natEq (eq_add_of_le sign)
  simp only [ZT.toZ_mul,ZT.toZ_add,ZT.toZ_neg,ZT.toZ_ofNat] at e ⊢
  simp only [ZT.toZ,Q.mk_mul,Q.mk_add,
    map_mul,map_add] at e p ⊢
  linear_combination -e - Groth.ι (Q.mk Γ D)*p

#print axioms accumulate
#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRealTrace

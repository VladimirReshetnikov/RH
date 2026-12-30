import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianFiniteSumSquaredNorm
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws

/-! # Uniform squared bounds for a Gaussian sum

The factor of two on each squared norm is retained in the result.
This permits a contraction test with an additive squared tolerance
without constructing a rational half. -/

set_option autoImplicit false
set_option maxHeartbeats 1210000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianFiniteSumSquaredNorm

open_ipra

open RationalAlgebra (multiply_commutative multiply_add)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE transitive)
open RationalArithmetic (add multiply subst_add multiply_monotone)
open RationalFiniteSum (termwiseLE subst_term sum_monotone)
open RationalNormalForm (wellFormed)
open RationalOrderLaws (rationalLE_add_nonneg)
open RationalSignedInteger (natCode natCode_nonnegative)
open RationalSumAdditivity (added_term sum_additive)
open RationalSumConstants (constantBody term_constant sum_constant)
open GaussianRationalMetric (qnormSq subst_qnormSq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {N x C : PTm n}

def twiceBound (f : PTm 2) (N x C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let u := qnormSq (inst2 f (var 0) (Syn.shift x))
    rationalLE (add u u) (Syn.shift C))

ipra_subst twiceBound [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_qnormSq,
  subst_add,subst_rationalLE]

theorem twice_sum_norms (hc : Γ ⊢[PRAAx] wellFormed C)
    (h : Γ ⊢[PRAAx] twiceBound f N x C) :
    let v := RationalFiniteSum.sum (normBody f) N x
    Γ ⊢[PRAAx] rationalLE (add v v) (multiply (natCode N) C) := by
  intro v
  have e := (sum_constant N C hc).eqTrans (multiply_commutative C (natCode N))
  refine rationalLE_congr (sum_additive (normBody f) (normBody f) N x x) e ?_
  apply sum_monotone
  unfold termwiseLE
  ipra_enter [hi] using [subst_term,subst_rationalLE,subst_pairT]
  refine rationalLE_congr (added_term (normBody f) (normBody f) _ _ _).eqSymm (.eqRefl _) ?_
  simpa only [norm_term,term_constant,Syn.shift,inst2,subst_qnormSq,subst_add] using h.allOpen.wk.impE hi

theorem twice_norm_sum (hc : Γ ⊢[PRAAx] wellFormed C)
    (h : Γ ⊢[PRAAx] twiceBound f N x C) :
    let w := qnormSq (GaussianRationalFiniteSum.sum f N x)
    Γ ⊢[PRAAx] rationalLE (add w w) (multiply (natCode N) (multiply (natCode N) C)) := by
  intro w
  have s := finite_sum_squared_norm (Γ := Γ) f N x
  have le := multiply_monotone _ _ _ (natCode_nonnegative N) (twice_sum_norms hc h)
  exact transitive (rationalLE_add_nonneg s s)
    (rationalLE_congr (multiply_add _ _ _) (.eqRefl _) le)

#print axioms twice_sum_norms
#print axioms twice_norm_sum

end LeanProofs.IPRA.Analysis.GaussianFiniteSumSquaredNorm

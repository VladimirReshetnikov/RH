import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotRing

/-! Sum integral Gaussian coefficients and their residue representatives in parallel. Equality of the reductions is preserved even when signed contributions cancel. -/

set_option autoImplicit false
set_option maxHeartbeats 1560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd qmul qadd_canonical qmul_canonical)
open GaussianRationalSyntheticCoefficientValues
  (qadd_recode_left qadd_recode_right qmul_recode_left qmul_recode_right)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_canonical qadd_congr qmul_congr)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq)
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_zero signed_one)
open SourceCoefficientReductionIntegerReading
  (integerPos integerNeg subst_integerPos subst_integerNeg integral subst_integral integer_parts_of_reading)
open SourceCoefficientReductionIntegralCoefficients (integral_sum)
open SourceCoefficientReductionIntegerReading (integral_add integral_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integer_lift_zero (q : PTm n) : Γ ⊢[PRAAx] integerLift q qzero ≐ zero := by
  have read := (recode_eq (Γ := Γ) _ qzero_canonical).eqTrans signed_zero.eqSymm
  have h := integer_parts_of_reading _ _ _ read
  unfold integerLift
  ipra_rw [h.andE₁,h.andE₂,monus_zero]
  ipra_ring

def liftedTerms (f g : PTm 2) (q N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    integral (inst2 f (var 0) (Syn.shift x)) ⋏
    rem (integerLift (Syn.shift q) (inst2 f (var 0) (Syn.shift x))) (Syn.shift q) ≐
      rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift q))
ipra_subst liftedTerms [Syn.subst_shift,Syn.shift_subst]

theorem lift_sum (f g : PTm 2) (q N x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] liftedTerms f g q N x y) :
    Γ ⊢[PRAAx] integral (GaussianRationalFiniteSum.sum f N x) ⋏
      rem (integerLift q (GaussianRationalFiniteSum.sum f N x)) q ≐ rem (ap2 (sumF g) N y) q := by
  ipra_induct_upto N using [subst_integral,subst_integerLift,GaussianRationalFiniteSum.subst_sum]
  · ipra_rw [GaussianRationalFiniteSum.sum_zero,sum_zero] using [subst_integral,subst_integerLift]
    exact .andI integral_zero (congrAp2 remF (integer_lift_zero _) (.eqRefl _))
  · ipra_step [ih,hi] with [hq] using [subst_integral,
      subst_integerLift,GaussianRationalFiniteSum.subst_sum]
    have term := h.allOpen.wk.wk.impE hi
    ipra_rw [GaussianRationalFiniteSum.sum_succ,sum_succ'] using [subst_integral,subst_integerLift]
    refine .andI (integral_add _ _ ih.andE₁ term.andE₁) ?_
    exact (lift_add _ _ _ hq ih.andE₁ term.andE₁).eqTrans
      (rem_add_congr (Common.pos_of_one_le hq) ih.andE₂ term.andE₂)

#print axioms integer_lift_zero
#print axioms lift_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

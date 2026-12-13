import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousOrder

/-! The image buffer evaluates to the selected part of W times A^h
on the linearly transformed power vector. No homogeneity assumption on
either input polynomial is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1640000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qmul_zero_left)
open GaussianRationalMonicReconstruction (spike subst_spike spike_hit spike_miss)
open RationalGaussianEmbedding (embed subst_embed)
open GaussianRationalPowerAlgebra (qmul_commutative)
open MonomialValue (monomial subst_monomial)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity)
open GaussianRationalPolynomialBuffers (zeros_evaluation added_evaluation)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalSyntheticDivision (qadd_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem order_row_value (M m N U W A B h d J i z : PTm n)
    (range : Γ ⊢[PRAAx] linearInRange M m N U) (hi : Γ ⊢[PRAAx] lt i J) :
    let b := succ d
    let R := homogeneousRow M m N b (pw b U) i d
    let w := linearApply M (powerVector b z U) m N
    Γ ⊢[PRAAx] evaluate (scaled R (exponentCoefficient (orderBuffer W A B h J) J i)) z ≐
      inst2 orderPartBody i (pairT w (selectedData W A B h d N)) := by
  refine (evaluation_linearity _ _ _).eqTrans (Prf.eqTrans ?_ (order_part_at _ _ _ _ _ _ _ _).eqSymm)
  refine (qmul_congr (order_buffer_at _ _ _ _ _ _ (le_of_lt hi)) (.eqRefl _)).eqTrans ?_
  ipra_cases (eq_or_ne (digitTotal (succ d) N i) d) as [ok,bad] with [range]
  · exact qmul_congr (spike_hit _ _ _ ok).eqSymm
      ((evaluate_congr (sel_one (eqb_of_eq ok)) (.eqRefl _)).eqTrans
        (linear_row_value _ _ _ _ _ _ _ (Common.one_le_succ _) range))
  · refine (qmul_congr (.eqRefl _) (evaluate_congr (sel_zero (eqb_of_ne bad)) (.eqRefl _))).eqTrans ?_
    refine (qmul_congr (.eqRefl _) (zeros_evaluation _ _)).eqTrans ((qmul_zero_right _).eqTrans ?_)
    exact ((qmul_congr (spike_miss _ _ _ bad) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm

theorem order_image_value (M m N U W A B h d J z : PTm n)
    (range : Γ ⊢[PRAAx] linearInRange M m N U) :
    let b := succ d
    let w := linearApply M (powerVector b z U) m N
    Γ ⊢[PRAAx] evaluate (orderImage M m N d (pw b U) W A B h J) z ≐
      orderPart W A B h d N J w := by
  let R := orderBuffer W A B h J
  let T := pw (succ d) U
  let w := linearApply M (powerVector (succ d) z U) m N
  have aux (L : PTm n) (hl : Γ ⊢[PRAAx] le L J) :
      Γ ⊢[PRAAx] evaluate (linearImagePrefix M m N (succ d) T d R J L) z ≐
        orderPart W A B h d N L w := by
    unfold T R w
    ipra_induct_upto L using [subst_evaluate,subst_linearImagePrefix,subst_linearApply,
      subst_powerVector,subst_orderPart,subst_orderBuffer,pw,subst_ap2]
    · exact (evaluate_congr (linear_image_zero _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
        ((zeros_evaluation _ _).eqTrans (GaussianRationalFiniteSum.sum_zero _ _).eqSymm)
    · ipra_step [ih,hi] with [range,hl] using [subst_evaluate,subst_linearImagePrefix,
        subst_linearApply,subst_powerVector,subst_orderPart,subst_orderBuffer,pw,subst_ap2,
        subst_linearInRange]
      refine (evaluate_congr (linear_image_step _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
      refine (added_evaluation _ _ _ _ (linear_image_prefix_length _ _ _ _ _ _ _ _ _)
        ((scaled_length _ _).eqTrans (homogeneous_row_length _ _ _ _ _ _ _))).eqTrans ?_
      refine Prf.eqTrans ?_ (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm
      exact qadd_congr ih (order_row_value _ _ _ _ _ _ _ _ _ _ _ _ range (lt_of_lt_of_le hi hl))
  exact aux J (le_refl _)

#print axioms order_row_value
#print axioms order_image_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

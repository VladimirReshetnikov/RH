import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkPart

/-! Apply a sparse matrix to a power vector before evaluating a homogeneous
part. The image buffer gives exactly the same value for any input program. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qmul_zero_left qadd_congr)
open GaussianRationalMonicReconstruction (spike_hit spike_miss)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity)
open GaussianRationalPolynomialBuffers (zeros_evaluation added_evaluation)
open GaussianRationalMonicReduction (evaluate_congr)
open MinorSubst (digitTotal seriesBuffer subst_seriesBuffer linearApply subst_linearApply
  powerVector subst_powerVector linearInRange subst_linearInRange homogeneousRow homogeneous_row_length
  linear_row_value linearImagePrefix subst_linearImagePrefix linear_image_prefix_length
  linear_image_zero linear_image_step)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def image (F : PTm 2) (x M m N d H J : PTm n) :=
  linearImagePrefix M m N (succ d) H d (seriesBuffer (coefficientBody F) J x) J J
ipra_subst image [subst_linearImagePrefix,subst_seriesBuffer]

theorem image_row (F : PTm 2) (x M m N U d J i z : PTm n)
    (range : Γ ⊢[PRAAx] linearInRange M m N U) (hi : Γ ⊢[PRAAx] lt i J) :
    let b := succ d
    let R := homogeneousRow M m N b (pw b U) i d
    let w := linearApply M (powerVector b z U) m N
    Γ ⊢[PRAAx] evaluate (scaled R (exponentCoefficient (seriesBuffer (coefficientBody F) J x) J i)) z ≐
      inst2 (partBody F) i (pairT w (partData x d N)) := by
  refine (evaluation_linearity _ _ _).eqTrans (Prf.eqTrans ?_ (part_at F _ _ _ _ _).eqSymm)
  refine (qmul_congr (buffer_at F _ _ _ (le_of_lt hi)) (.eqRefl _)).eqTrans ?_
  ipra_cases (eq_or_ne (digitTotal (succ d) N i) d) as [ok,bad] with [range]
  · exact qmul_congr (spike_hit _ _ _ ok).eqSymm
      ((evaluate_congr (sel_one (eqb_of_eq ok)) (.eqRefl _)).eqTrans
        (linear_row_value _ _ _ _ _ _ _ (Common.one_le_succ _) range))
  · refine (qmul_congr (.eqRefl _) (evaluate_congr (sel_zero (eqb_of_ne bad)) (.eqRefl _))).eqTrans ?_
    refine (qmul_congr (.eqRefl _) (zeros_evaluation _ _)).eqTrans ((qmul_zero_right _).eqTrans ?_)
    exact ((qmul_congr (spike_miss _ _ _ bad) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm

theorem image_value (F : PTm 2) (x M m N U d J z : PTm n)
    (range : Γ ⊢[PRAAx] linearInRange M m N U) :
    let b := succ d
    let w := linearApply M (powerVector b z U) m N
    Γ ⊢[PRAAx] evaluate (image F x M m N d (pw b U) J) z ≐ part F x d N J w := by
  let P := seriesBuffer (coefficientBody F) J x
  let T := pw (succ d) U
  let w := linearApply M (powerVector (succ d) z U) m N
  have aux (L : PTm n) (hl : Γ ⊢[PRAAx] le L J) :
      Γ ⊢[PRAAx] evaluate (linearImagePrefix M m N (succ d) T d P J L) z ≐ part F x d N L w := by
    unfold T P w
    ipra_induct_upto L using [subst_evaluate,subst_linearImagePrefix,subst_linearApply,
      subst_powerVector,subst_part,subst_seriesBuffer,pw,subst_ap2]
    · exact (evaluate_congr (linear_image_zero _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
        ((zeros_evaluation _ _).eqTrans (GaussianRationalFiniteSum.sum_zero _ _).eqSymm)
    · ipra_step [ih,hi] with [range,hl] using [subst_evaluate,subst_linearImagePrefix,
        subst_linearApply,subst_powerVector,subst_part,subst_seriesBuffer,pw,subst_ap2,
        subst_linearInRange]
      refine (evaluate_congr (linear_image_step _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
      refine (added_evaluation _ _ _ _ (linear_image_prefix_length _ _ _ _ _ _ _ _ _)
        ((scaled_length _ _).eqTrans (homogeneous_row_length _ _ _ _ _ _ _))).eqTrans ?_
      refine Prf.eqTrans ?_ (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm
      exact qadd_congr ih (image_row F _ _ _ _ _ _ _ _ _ range (lt_of_lt_of_le hi hl))
  exact aux J (le_refl _)

#print axioms image_row
#print axioms image_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

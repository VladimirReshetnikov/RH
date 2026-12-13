import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousNetwork

/-! The homogeneous image of any input buffer vanishes above the
slot radix width, even if the input has terms of many degrees. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient
  exponent_inside)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero sel_one)
open GaussianRationalPolynomialBuffers (zeros)
open GaussianRationalFubini (column_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row_radix_tail (M m N U d e i : PTm n)
    (h : Γ ⊢[PRAAx] linearInRange M m N U) (hi : Γ ⊢[PRAAx] le (pw (succ d) U) i) :
    let H := pw (succ d) U
    Γ ⊢[PRAAx] exponentCoefficient (homogeneousRow M m N (succ d) H e d) (d*H) i ≐ qzero := by
  intro H
  ipra_cases (eq_or_ne (digitTotal (succ d) N e) d) as [ok,bad] with [h,hi]
  · have e' : _ ⊢[PRAAx] homogeneousRow M m N (succ d) H e d ≐ linearRow M m N (succ d) H e :=
      sel_one (eqb_of_eq ok)
    ipra_rw [e'] using [subst_exponentCoefficient]
    ipra_cases (eq_or_ne (exponentCoefficient (linearRow M m N (succ d) H e) (d*H) i) qzero)
      as [z,live] with [h,hi,ok]
    · exact z
    · have w := degree_support_at _ _ _ _ _ _ (linear_row_support _ _ _ _ _ _ _ h ok (le_refl _)) live
      exact le_lt_absurd _ hi (degree_word_bound _ _ _ _ w (le_refl _))
  · have e' : _ ⊢[PRAAx] homogeneousRow M m N (succ d) H e d ≐ zeros (succ (d*H)) :=
      sel_zero (eqb_of_ne bad)
    ipra_rw [e'] using [subst_exponentCoefficient]
    exact linear_zero_coefficient _ _

theorem image_radix_tail (M m N U d P K L i : PTm n)
    (h : Γ ⊢[PRAAx] linearInRange M m N U) (hi : Γ ⊢[PRAAx] le (pw (succ d) U) i) :
    let H := pw (succ d) U
    Γ ⊢[PRAAx] exponentCoefficient (linearImagePrefix M m N (succ d) H d P K L)
      (d*H) i ≐ qzero := by
  refine (linear_image_prefix_coefficient _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine GaussianRationalMatrixFiniteSums.sum_zero_of_terms _ _ _ ?_
  ipra_enter [_he] with [h,hi] using [subst_pairT,subst_linearInRange,subst_linearImageData,
    pw,subst_ap2]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((linear_grid_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
  exact (qmul_congr (.eqRefl _) (row_radix_tail _ _ _ _ _ _ _ h hi)).eqTrans (qmul_zero_right _)

#print axioms row_radix_tail
#print axioms image_radix_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousImage

/-! Read a homogeneous image as a power series over exactly the slot
words. The polynomial buffer may have additional zero padding. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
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
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bufferBody : PTm 2 :=
  exponentCoefficient (fstT (var 1)) (sndT (var 1)) (var 0)

theorem buffer_body_at (P D i : PTm n) :
    Γ ⊢[PRAAx] inst2 bufferBody i (pairT P D) ≐ exponentCoefficient P D i := by
  ipra_eval [bufferBody,subst_exponentCoefficient]

theorem buffer_series (P D z : PTm n) (len : Γ ⊢[PRAAx] length P ≐ succ D) :
    Γ ⊢[PRAAx] evaluate P z ≐ seriesValue bufferBody (succ D) (pairT P D) z := by
  refine (GaussianBivariatePowerExpansion.evaluate_power_sum _ _ _ len).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [GaussianRationalPowerExpansion.subst_data,subst_pairT]
  refine (GaussianRationalPowerExpansion.term_body_at _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (series_entry_at _ _ _ _).eqSymm
  exact qmul_congr ((buffer_body_at _ _ _).eqTrans
    (exponent_inside _ _ _ (Order.le_of_lt_succ hi))).eqSymm (.eqRefl _)

theorem image_series (M m N U d P K L z : PTm n)
    (h : Γ ⊢[PRAAx] linearInRange M m N U) :
    let H := pw (succ d) U
    let R := linearImagePrefix M m N (succ d) H d P K L
    Γ ⊢[PRAAx] evaluate R z ≐ seriesValue bufferBody H (pairT R (d*H)) z := by
  intro H R
  let x := pairT (pairT R (d*H)) z
  let f := seriesEntry bufferBody
  have size := eq_add_of_le (radix_width (Γ := Γ) d U)
  have tail : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (offB f) (monus (succ (d*H)) H)
      (pairT H x) ≐ qzero := by
    refine GaussianRationalMatrixFiniteSums.sum_zero_of_terms _ _ _ ?_
    unfold x R H
    ipra_enter [_hj] with [h] using [subst_pairT,pw,subst_ap2,subst_linearInRange,
      subst_linearImagePrefix]
    refine (GaussianRationalFiniteProduct.offset_at _ _ _ _).eqTrans
      ((series_entry_at _ _ _ _).eqTrans ?_)
    exact (qmul_congr ((buffer_body_at _ _ _).eqTrans
      (image_radix_tail _ _ _ _ _ _ _ _ _ h (le_add_right _ _))) (.eqRefl _)).eqTrans
        (GaussianRationalSyntheticDivision.qmul_zero_left _)
  refine (buffer_series _ _ _ (linear_image_prefix_length _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (GaussianRationalFiniteSum.sum_index_congr f size (.eqRefl x)).eqTrans
    ((GaussianRationalMatrixFiniteSums.sum_split _ _ _ _).eqTrans ?_)
  exact (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) tail).eqTrans
    (GaussianReciprocalHorner.qadd_zero_right _ (GaussianRationalFiniteSum.sum_canonical _ _ _))

#print axioms buffer_body_at
#print axioms buffer_series
#print axioms image_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousAddress

/-! Trim the power expansion of a retained divided row to the radix
width. Its nominal degree may be larger, but every dropped term vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero evaluate)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalLowCoefficientConvolution (exponent_inside)
open GaussianRationalPowerExpansion (term_body_at)
open GaussianRationalFiniteProduct (offset_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem radix_width (d U : PTm n) :
    Γ ⊢[PRAAx] le (pw (succ d) U) (succ (d*pw (succ d) U)) := by
  ipra_cases (zero_or_succ d) as [hz,hs]
  · ipra_rw [hz] using [pw,subst_ap2]
    exact le_congr (pw_base_one U).eqSymm (congrSucc (zero_mul _).eqSymm) (le_refl one)
  · have hd := le_congr (.eqRefl _) hs.eqSymm (Common.one_le_succ _)
    exact le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hd)) (le_succ_self _)

theorem divided_term_tail (M m N U d i z j : PTm n)
    (h : Γ ⊢[PRAAx] linearInRange M m N U) (hd : Γ ⊢[PRAAx] digitTotal (succ d) N i ≐ d)
    (hj : Γ ⊢[PRAAx] le j (d*pw (succ d) U)) (lo : Γ ⊢[PRAAx] le (pw (succ d) U) j) :
    Γ ⊢[PRAAx] inst2 GaussianRationalPowerExpansion.termBody j
      (GaussianRationalPowerExpansion.data (dividedRow M m N U d i) (d*pw (succ d) U) z) ≐ qzero := by
  have zero : Γ ⊢[PRAAx] dividedEntry M m N U d i j ≐ qzero := by
    refine .orE (eq_or_ne (dividedEntry M m N U d i j) qzero) Prf.hyp0 ?_
    exact le_lt_absurd _ lo.wk (divided_entry_live _ _ _ _ _ _ _ h.wk hd.wk Prf.hyp0)
  refine (term_body_at _ _ _ _).eqTrans ?_
  exact (qmul_congr ((exponent_inside _ _ _ hj).eqSymm.eqTrans zero) (.eqRefl _)).eqTrans
    (qmul_zero_left _)

theorem divided_trim (M m N U d i z : PTm n)
    (h : Γ ⊢[PRAAx] linearInRange M m N U) (hd : Γ ⊢[PRAAx] digitTotal (succ d) N i ≐ d) :
    let H := pw (succ d) U
    Γ ⊢[PRAAx] evaluate (dividedRow M m N U d i) z ≐
      GaussianRationalFiniteSum.sum GaussianRationalPowerExpansion.termBody H
        (GaussianRationalPowerExpansion.data (dividedRow M m N U d i) (d*H) z) := by
  intro H
  let f := GaussianRationalPowerExpansion.termBody
  let x := GaussianRationalPowerExpansion.data (dividedRow M m N U d i) (d*H) z
  have size := eq_add_of_le (radix_width (Γ := Γ) d U)
  have tail : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (offB f) (monus (succ (d*H)) H)
      (pairT H x) ≐ qzero := by
    refine GaussianRationalMatrixFiniteSums.sum_zero_of_terms _ _ _ ?_
    unfold x H
    ipra_enter [hj] with [h,hd,size] using [subst_pairT,pw,subst_ap2,subst_linearInRange,
      subst_digitTotal,subst_dividedRow,GaussianRationalPowerExpansion.subst_data]
    have top := lt_congr (.eqRefl _) size.eqSymm
      (le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ hj))
    exact (offset_at _ _ _ _).eqTrans
      (divided_term_tail _ _ _ _ _ _ _ _ h hd (Order.le_of_lt_succ top) (le_add_right _ _))
  refine (GaussianBivariatePowerExpansion.evaluate_power_sum _ _ _
      (divided_row_length _ _ _ _ _ _ hd)).eqTrans ?_
  refine (GaussianRationalFiniteSum.sum_index_congr f size (.eqRefl x)).eqTrans
    ((GaussianRationalMatrixFiniteSums.sum_split _ _ _ _).eqTrans ?_)
  exact (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) tail).eqTrans
    (GaussianReciprocalHorner.qadd_zero_right _ (GaussianRationalFiniteSum.sum_canonical _ _ _))

#print axioms radix_width
#print axioms divided_term_tail
#print axioms divided_trim

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

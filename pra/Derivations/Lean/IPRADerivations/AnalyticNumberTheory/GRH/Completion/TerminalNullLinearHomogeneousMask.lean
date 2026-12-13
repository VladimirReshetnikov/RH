import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousRead

/-! Keep only degree-d rows of the divided kernel. Their row series
evaluate to the original divided polynomial, while all other rows evaluate to zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qmul evaluate)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalMonicReconstruction (spike subst_spike spike_hit spike_miss)
open GaussianRationalReciprocal (power)
open GaussianRationalFubini (row_entry column_entry)
open GaussianRationalLowCoefficientConvolution (exponent_inside)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def retainedEntry (M m N U d i j : PTm n) :=
  spike d (dividedEntry M m N U d i j) (digitTotal (succ d) N i)
ipra_subst retainedEntry [subst_spike,subst_dividedEntry,subst_digitTotal]

def kernelData (M m N U d : PTm n) := pairT (pairT M m) (pairT (pairT N U) d)
ipra_subst kernelData

def kernelBody : PTm 3 :=
  let a := fstT (var 2)
  let v := sndT (var 2)
  let b := fstT v
  retainedEntry (fstT a) (sndT a) (fstT b) (sndT b) (sndT v) (var 0) (var 1)

theorem kernel_body_at (M m N U d i j : PTm n) :
    Γ ⊢[PRAAx] inst3 kernelBody i j (kernelData M m N U d) ≐ retainedEntry M m N U d i j := by
  ipra_eval [kernelBody,kernelData,subst_retainedEntry]

theorem kernel_row_term (M m N U d i z j : PTm n) :
    Γ ⊢[PRAAx] inst2 (seriesEntry (GaussianRationalFubini.rowBody kernelBody)) j
      (pairT (pairT i (kernelData M m N U d)) z) ≐ qmul (retainedEntry M m N U d i j) (power z j) := by
  refine (series_entry_at _ _ _ _).eqTrans ?_
  exact qmul_congr ((row_entry _ _ _ _).eqTrans (kernel_body_at _ _ _ _ _ _ _)) (.eqRefl _)

def kernelSeries (M m N U d i z : PTm n) :=
  seriesValue (GaussianRationalFubini.rowBody kernelBody) (pw (succ d) U)
    (pairT i (kernelData M m N U d)) z
ipra_subst kernelSeries [subst_seriesValue,subst_kernelData]

theorem kernel_series_zero (M m N U d i z : PTm n)
    (hd : Γ ⊢[PRAAx] neg (digitTotal (succ d) N i ≐ d)) :
    Γ ⊢[PRAAx] kernelSeries M m N U d i z ≐ qzero := by
  refine GaussianRationalMatrixFiniteSums.sum_zero_of_terms _ _ _ ?_
  ipra_enter [_hj] with [hd] using [subst_pairT,pw,subst_ap2,subst_kernelData,subst_digitTotal]
  refine (kernel_row_term _ _ _ _ _ _ _ _).eqTrans ?_
  exact (qmul_congr (spike_miss _ _ _ hd) (.eqRefl _)).eqTrans (qmul_zero_left _)

theorem kernel_series_valid (M m N U d i z : PTm n)
    (h : Γ ⊢[PRAAx] linearInRange M m N U) (hd : Γ ⊢[PRAAx] digitTotal (succ d) N i ≐ d) :
    Γ ⊢[PRAAx] kernelSeries M m N U d i z ≐ evaluate (dividedRow M m N U d i) z := by
  refine Prf.eqTrans ?_ (divided_trim _ _ _ _ _ _ _ h hd).eqSymm
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hd] using [subst_pairT,pw,subst_ap2,subst_kernelData,subst_digitTotal,
    subst_dividedRow,GaussianRationalPowerExpansion.subst_data]
  have bound := Order.le_of_lt_succ (lt_of_lt_of_le hj (radix_width _ _))
  refine (kernel_row_term _ _ _ _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (GaussianRationalPowerExpansion.term_body_at _ _ _ _).eqSymm
  exact qmul_congr ((spike_hit _ _ _ hd).eqTrans (exponent_inside _ _ _ bound)) (.eqRefl _)

#print axioms kernel_body_at
#print axioms kernel_row_term
#print axioms kernel_series_zero
#print axioms kernel_series_valid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

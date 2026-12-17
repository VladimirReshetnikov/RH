import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingHeights
import IPRADerivations.Foundations.FilteredWordCount

/-!
# Bounding the number of retained fillings by the number of box labelings

A retained word has one digit per column. Its digit fits the actual column
horizon, so the product of the horizons bounds the count. If each column
dimension is at most `q`, the product is at most `q` to the total height.
This argument uses the filter alone and needs no validity condition on
the matrices or the original row selections.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.FillingCountBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingProductAction
  (columnHorizon subst_columnHorizon fillingRadix subst_fillingRadix retainedFillingCount
    subst_retainedFillingCount retainedFillingWord subst_retainedFillingWord retained_filling_column)
open LeanProofs.IPRA.Foundations.FilteredWordCount (fits retainedFit count_le_prod)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFillingAction (heightSum subst_heightSum height_sum_zero height_sum_succ
  dimensions subst_dimensions dimension_le)
open GaussianRationalTupleExpansion (tupleData subst_tupleData)
open private horizonBody wordMask from
  IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingProductAction

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d q : PTm n}

def labelingCount (D d : PTm n) := ap2 (prodF horizonBody) d D

ipra_subst labelingCount

private theorem horizon_at (D k : PTm n) :
    inst2 horizonBody k D = columnHorizon (entry D k) := by
  ipra_eval [horizonBody,subst_columnHorizon,subst_entry]

theorem retained_le_labelings (D d : PTm n) :
    Γ ⊢[PRAAx] le (retainedFillingCount D d) (labelingCount D d) := by
  refine count_le_prod (K := wordMask) (R := horizonBody) (B := fillingRadix D d)
    (d := d) (x := tupleData (fillingRadix D d) d D) (z := D) ?_
  simp only [retainedFit,Syn.shift,subst_tupleData,subst_fillingRadix]
  change Γ ⊢[PRAAx] Fm.all (lt (var 0) (retainedFillingCount (Syn.shift D) (Syn.shift d)) ⟶
    fits horizonBody (fillingRadix (Syn.shift D) (Syn.shift d)) (Syn.shift d) (Syn.shift D)
      (retainedFillingWord (Syn.shift D) (Syn.shift d) (var 0)))
  unfold fits
  ipra_enter [hi,hk] using [subst_retainedFillingCount,subst_fillingRadix,subst_retainedFillingWord]
  rw [horizon_at]
  exact (retained_filling_column _ _ _ _ hi hk).andE₁

theorem labelings_le (hm : Γ ⊢[PRAAx] dimensions D d q) :
    Γ ⊢[PRAAx] le (labelingCount D d) (pw q (heightSum D d)) := by
  ipra_qfind_upto d with
    (le (labelingCount (Syn.shift D) (var 0)) (pw (Syn.shift q) (heightSum (Syn.shift D) (var 0))))
    (le_QF _ _) [subst_labelingCount,subst_heightSum]
  · unfold labelingCount
    ipra_rw [prod_zero,height_sum_zero,pw_zero]
    exact le_refl _
  · ipra_step [ih,hk] with [hm] using [subst_dimensions,subst_labelingCount,subst_heightSum]
    unfold labelingCount
    ipra_rw [Foundations.MixedRadix.prod_succ',height_sum_succ,pw_add]
    rw [horizon_at]
    exact Common.mul_le_mul ih (pw_le_pw _ (dimension_le hm hk))

theorem retained_count_le (hm : Γ ⊢[PRAAx] dimensions D d q) :
    Γ ⊢[PRAAx] le (retainedFillingCount D d) (pw q (heightSum D d)) :=
  le_trans (retained_le_labelings _ _) (labelings_le hm)

#print axioms retained_count_le

end LeanProofs.IPRA.Analysis.FillingCountBound

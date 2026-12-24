import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.SortedReciprocalGap
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.LabelPrefixComparison

/-! # Ordinary label comparisons from complete counts

A single estimate on the weighted counts for each pair of label
columns handles every prefix and every representation of its mask.
No condition on the order of labels of equal size is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BinaryDamping (sorted thresholdGap indicator sum_indicator ordinary)
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open RationalDivision (rationalEq_of_eq rationalEq_refl)
open RationalMask (pick)
open RationalTwoSidedGap (transport)

def labelColumn (A : PTm 3) (j : PTm 1) : PTm 2 := inst3 A (var 0) (inst1 j (var 1)) (var 1)

theorem label_column_at (A : PTm 3) (i j : PTm 1) :
    inst2 (labelColumn A j) i (var 0) = inst3 A i j (var 0) := by
  rw [inst2]
  simp only [labelColumn,subst_inst3,subst_inst1,Syn.subst_var,Matrix.cons_val_one,
    Matrix.cons_val_zero,inst1_var]

theorem ordinaryPrefix.of_thresholds {M : PRAModel} {x : M.V} {u : PTm 2} {A : PTm 3}
    {r K C H Z : PTm 1} (h : sorted M x u K)
    (size : ∀ l, lt l K ∈ theory M x → le one (inst2 u l (var 0)) ∈ theory M x)
    (rank : ∀ l, lt l K ∈ theory M x → lt l (C * inst2 u l (var 0)) ∈ theory M x)
    (room : le (H+C) Z ∈ theory M x)
    (full : ∀ i j, lt i r ∈ theory M x → lt j r ∈ theory M x →
      thresholdGap M x u (indicator (labelColumn A j) i) (indicator (labelColumn A zero) i) K H) :
    ordinaryPrefix M x u A r K Z := by
  intro i j k hi hj cut F G f g
  have early (l : PTm 1) (hl : lt l k ∈ theory M x) := ipra_fact [hl,cut] => lt_of_lt_of_le hl cut
  have read (j : PTm 1) (F : PTm 2)
      (terms : ∀ l, lt l K ∈ theory M x → pick M x ((inst3 A l j (var 0) ≐ i) ∈ theory M x)
        (inst2 F l (var 0)) (inst2 (ordinary u) l (var 0))) :=
    sum_indicator (F := F) (f := labelColumn A j) (b := i) (K := k)
      (fun l hl => size l (early l hl)) (by
        intro l hl
        rw [label_column_at]
        exact terms l (early l hl))
  ipra_derive [bound := h.indicator_gap size rank (full i j hi hj) room cut,
    left := read j F f,right := read zero G g]
  exact transport (rationalEq_of_eq left.eqSymm) (rationalEq_of_eq right.eqSymm) (rationalEq_refl _) bound

#print axioms label_column_at
#print axioms ordinaryPrefix.of_thresholds

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

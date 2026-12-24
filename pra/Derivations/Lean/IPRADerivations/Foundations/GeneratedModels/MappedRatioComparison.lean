import IPRADerivations.Foundations.GeneratedModels.PairedProductComparison
import IPRADerivations.Foundations.GeneratedModels.BoundedInjections
import IPRADerivations.Foundations.HistogramRatioComparison

/-! # Comparing products through a map with varying multiplicities

Use a comparison on each source row and a separate inequality
on each target fiber. A target of ratio one can receive arbitrarily
many rows. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Foundations.NaturalHistogram

open_ipra
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open GeneratedModels (boundedInto_iff)
open GeneratedModels.TermHull (bounded_iff)
open FamilyComposition (mapFamily map_family_at)
open WeightedSelection (mixed_product_le)

variable {M : PRAModel} {x : M.V} {N J y z u d : PTm 1} {A B g F H : PTm 2}

theorem mapped_ratio_le (fit : ∀ i, lt i J ∈ theory M x → lt (inst2 g i z) N ∈ theory M x)
    (pos : ∀ j, lt j N ∈ theory M x → le one (inst2 B j u) ∈ theory M x)
    (source : ∀ i, lt i J ∈ theory M x →
      le (inst2 F i y * inst2 B (inst2 g i z) u)
        (inst2 H i y * inst2 A (inst2 g i z) u) ∈ theory M x)
    (target : ∀ j, lt j N ∈ theory M x →
      le (pw (inst2 A j u) (count g J z j) * pw (inst2 B j u) d)
        (pw (inst2 B j u) (count g J z j) * pw (inst2 A j u) d) ∈ theory M x) :
    le (ap2 (prodF F) J y * pw (ap2 (prodF B) N u) d)
      (ap2 (prodF H) J y * pw (ap2 (prodF A) N u) d) ∈ theory M x := by
  have rows := (bounded_iff M x (le
    (pw (inst2 A (var 0) (Syn.shift u)) (count g (Syn.shift J) (Syn.shift z) (var 0)) *
      pw (inst2 B (var 0) (Syn.shift u)) (Syn.shift d))
    (pw (inst2 B (var 0) (Syn.shift u)) (count g (Syn.shift J) (Syn.shift z) (var 0)) *
      pw (inst2 A (var 0) (Syn.shift u)) (Syn.shift d))) trivial N).mpr (by
      simpa only [subst_le,PTm.subst_mul,pw,subst_ap2,subst_count,subst_inst2,Syn.subst_var,
        Syn.inst_zero,Syn.subst_inst_shift] using target)
  have good := (bounded_iff M x (le one (inst2 (mapFamily B g) (var 0)
    (Syn.shift (pairT u z)))) trivial J).mpr (by
      simp only [subst_le,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,
        one,PTm.subst_zero,PTm.subst_succ]
      intro i hi
      ipra_derive [ok := pos _ (fit i hi)]
      exact le_congr (.eqRefl _) (map_family_at B g i u z).eqSymm ok)
  have step := mixed_product_le (M := M) (x := x) (N := J) (F := F) (H := H)
    (G := mapFamily B g) (K := mapFamily A g) (y := y) (z := pairT u z) (by
      intro i hi
      ipra_derive [h := source i hi]
      exact le_congr (congrMul (.eqRefl _) (map_family_at B g i u z).eqSymm)
        (congrMul (.eqRefl _) (map_family_at A g i u z).eqSymm) h)
  ipra_derive [step,rows,good,bound := boundedInto_iff.mpr fit]
  have cap := product_ratio_le_of_counts A B g N J u z d bound rows
  apply Common.mul_cancel_le (prod_one_le_bounded _ _ _ good)
  ipra_le! with [step,cap]

#print axioms mapped_ratio_le

end LeanProofs.IPRA.Foundations.NaturalHistogram

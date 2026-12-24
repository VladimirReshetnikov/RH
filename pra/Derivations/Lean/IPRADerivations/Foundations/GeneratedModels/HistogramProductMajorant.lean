import IPRADerivations.Foundations.GeneratedModels.PairedProductComparison
import IPRADerivations.Foundations.HistogramProductBound

/-! # Transferring a product bound through a list with bounded multiplicities

An index can occur up to d times. At each position the ratio F/H
is bounded by the corresponding A/B. Only B must be positive.
The parameters for the majorant, the index list and the two
products being compared are independent. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Foundations.NaturalHistogram

open_ipra
open FamilyComposition (map_family_at)
open GeneratedModels (theory)
open GeneratedModels.TermHull (bounded_iff)
open ModelCompleteness (PRAModel)
open WeightedSelection (product_ratio_le)

variable {M : PRAModel} {x : M.V} {N J y z u d R : PTm 1} {A B g F H : PTm 2}

structure boundedCopies (M : PRAModel) (x : M.V) (g : PTm 2) (N J z d : PTm 1) : Prop where
  fit : ∀ i, lt i J ∈ theory M x → lt (inst2 g i z) N ∈ theory M x
  cap : ∀ b, lt b N ∈ theory M x → le (count g J z b) d ∈ theory M x

theorem boundedCopies.majorant (copies : boundedCopies M x g N J z d)
    (pos : ∀ i, lt i N ∈ theory M x → le one (inst2 B i u) ∈ theory M x)
    (ordered : ∀ i, lt i N ∈ theory M x → le (inst2 B i u) (inst2 A i u) ∈ theory M x)
    (full : le (ap2 (prodF A) N u) (R * ap2 (prodF B) N u) ∈ theory M x)
    (rows : ∀ i, lt i J ∈ theory M x →
      le (inst2 F i y * inst2 B (inst2 g i z) u)
        (inst2 H i y * inst2 A (inst2 g i z) u) ∈ theory M x) :
    le (ap2 (prodF F) J y) (pw R d * ap2 (prodF H) J y) ∈ theory M x := by
  have fit := (bounded_iff M x (lt (inst2 g (var 0) (Syn.shift z)) (Syn.shift N)) trivial J).mpr
    (by simpa only [subst_lt,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using copies.fit)
  have cap := (bounded_iff M x (le (count g (Syn.shift J) (Syn.shift z) (var 0))
    (Syn.shift d)) trivial N).mpr (by
      simpa only [subst_le,subst_count,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using copies.cap)
  have ord := (bounded_iff M x (le (inst2 B (var 0) (Syn.shift u)) (inst2 A (var 0) (Syn.shift u)))
    trivial N).mpr (by simpa only [subst_le,subst_inst2,Syn.subst_var,Syn.inst_zero,
      Syn.subst_inst_shift] using ordered)
  have positive (T : PTm 2) (L v : PTm 1)
      (h : ∀ i, lt i L ∈ theory M x → le one (inst2 T i v) ∈ theory M x) :
      le one (ap2 (prodF T) L v) ∈ theory M x := by
    have all := (bounded_iff M x (le one (inst2 T (var 0) (Syn.shift v))) trivial L).mpr
      (by simpa only [subst_le,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,
        one,PTm.subst_zero,PTm.subst_succ] using h)
    exact ipra_fact [all] => prod_one_le_bounded T v L all
  have total := ipra_fact [fit,cap,ord,good := positive B N u pos,full] =>
    product_le_of_count_le A B g N J u z d R fit cap ord good full
  refine product_ratio_le ?_ (positive _ _ _ ?_) total
  · intro i hi
    ipra_derive [bound := rows i hi]
    exact le_congr (congrMul (.eqRefl _) (map_family_at B g i u z).eqSymm)
      (congrMul (.eqRefl _) (map_family_at A g i u z).eqSymm) bound
  · intro i hi
    ipra_derive [good := pos _ (copies.fit i hi)]
    exact le_congr (.eqRefl _) (map_family_at B g i u z).eqSymm good

#print axioms boundedCopies.majorant

end LeanProofs.IPRA.Foundations.NaturalHistogram

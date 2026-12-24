import IPRADerivations.Foundations.GeneratedModels.MappedRatioComparison
import IPRADerivations.Foundations.GeneratedModels.WeightedSelection

/-! # Selected products with bounded multiplicities

Unselected source rows have ratio one. Their sizes need not agree
with the targets, and unselected targets need no multiplicity bound. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Foundations.WeightedSelection

open_ipra
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count)

variable {M : PRAModel} {x : M.V} {N I y z d : PTm 1} {U V W S g : PTm 2}
open GeneratedModels (mem_neg_iff)

private theorem ordered (U S : PTm 2) (j y : PTm 1) :
    le (inst2 (base U) j y) (inst2 (factor U S) j y) ∈ theory M x := by
  simp only [factor,inst2,PTm.subst_add]
  ipra_derive []
  exact le_add_right _ _

private theorem neutral {j : PTm 1} (U : PTm 2) (no : ¬ selected M x S j y) :
    (inst2 (factor U S) j y ≐ inst2 (base U) j y) ∈ theory M x := by
  simp only [factor,inst2,PTm.subst_add,subst_eqb,PTm.subst_zero]
  ipra_derive [miss := mem_neg_iff.mpr no]
  exact (congrAdd (.eqRefl _) (eqb_of_ne miss)).eqTrans (add_zero _)

theorem weight_power_le (fit : ∀ i, lt i I ∈ theory M x → lt (inst2 g i z) N ∈ theory M x)
    (rows : ∀ i, lt i I ∈ theory M x → selected M x W i z →
      selected M x S (inst2 g i z) y ∧ (inst2 V i z ≐ inst2 U (inst2 g i z) y) ∈ theory M x)
    (cap : ∀ j, lt j N ∈ theory M x → selected M x S j y → le (count g I z j) d ∈ theory M x) :
    le (weight V W I z * pw (denominator U N y) d)
      (denominator V I z * pw (weight U S N y) d) ∈ theory M x := by
  refine NaturalHistogram.mapped_ratio_le (A := factor U S) (B := base U)
    (F := factor V W) (H := base V) (y := z) (u := y) fit ?_ ?_ ?_
  · intro j _
    simp only [base,inst2,PTm.subst_succ]
    ipra_derive []
    exact Common.one_le_succ _
  · intro i hi
    by_cases hit : selected M x W i z
    · obtain ⟨take,eq⟩ := rows i hi hit
      simp only [factor,base,inst2,PTm.subst_add,PTm.subst_succ,subst_eqb,PTm.subst_zero]
      ipra_derive [eq,hit,take]
      ipra_rw [eqb_of_eq hit,eqb_of_eq take,eq]
      exact le_congr (.eqRefl _) (mul_comm _ _) (le_refl _)
    · ipra_derive [off := neutral V hit,ord := ordered (M := M) (x := x) U S (inst2 g i z) y]
      exact le_congr (congrMul off.eqSymm (.eqRefl _)) (.eqRefl _) (mul_le_mul_left _ ord)
  · intro j hj
    by_cases hit : selected M x S j y
    · exact ipra_fact [ord := ordered (M := M) (x := x) U S j y,bound := cap j hj hit] =>
        NaturalHistogram.ratio_power ord bound
    · ipra_derive [eq := neutral U hit]
      ipra_rw* [eq] using [pw]
      exact le_refl _

#print axioms weight_power_le

end LeanProofs.IPRA.Foundations.WeightedSelection

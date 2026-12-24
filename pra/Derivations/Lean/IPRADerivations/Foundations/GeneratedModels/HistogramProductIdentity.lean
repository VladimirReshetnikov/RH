import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.GeneratedModels.BoundedInjections
import IPRADerivations.Foundations.GeneratedModels.WeightedSelection
import IPRADerivations.Foundations.HistogramProductEquality

/-! # Product identities from the sizes of fibers

At a point of a model it suffices to check the map and the fiber
conditions on named terms, even for nonstandard lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Foundations.NaturalHistogram

open_ipra
open FamilyComposition (mapFamily map_family_at)
open GeneratedModels (theory boundedInto_iff)
open GeneratedModels.TermHull (bounded_iff)
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} {N J y z d : PTm 1} {A B g F H : PTm 2}

theorem mapped_product_eq (rows : ∀ i, lt i J ∈ theory M x →
    (inst2 F i z ≐ inst2 A (inst2 g i z) y) ∈ theory M x) :
    (ap2 (prodF F) J z ≐ ap2 (prodF (mapFamily A g)) J (pairT y z)) ∈ theory M x := by
  have all := (bounded_iff M x (inst2 F (var 0) (Syn.shift z) ≐
    inst2 (mapFamily A g) (var 0) (Syn.shift (pairT y z))) trivial J).mpr (by
      simp only [Fm.subst_eq,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      intro i hi
      ipra_derive [row := rows i hi]
      exact row.eqTrans (map_family_at A g i y z).eqSymm)
  exact ipra_fact [all] => prod_congr_bounded _ _ _ _ _ all

theorem mapped_ratio_eq (fit : ∀ i, lt i J ∈ theory M x → lt (inst2 g i z) N ∈ theory M x)
    (num : ∀ i, lt i J ∈ theory M x → (inst2 F i z ≐ inst2 A (inst2 g i z) y) ∈ theory M x)
    (den : ∀ i, lt i J ∈ theory M x → (inst2 H i z ≐ inst2 B (inst2 g i z) y) ∈ theory M x)
    (rows : ∀ j, lt j N ∈ theory M x →
      (pw (inst2 A j y) (count g J z j) * pw (inst2 B j y) d ≐
        pw (inst2 B j y) (count g J z j) * pw (inst2 A j y) d) ∈ theory M x) :
    (ap2 (prodF F) J z * pw (ap2 (prodF B) N y) d ≐
      ap2 (prodF H) J z * pw (ap2 (prodF A) N y) d) ∈ theory M x := by
  have all := (bounded_iff M x
    (pw (inst2 A (var 0) (Syn.shift y)) (count g (Syn.shift J) (Syn.shift z) (var 0)) *
      pw (inst2 B (var 0) (Syn.shift y)) (Syn.shift d) ≐
    pw (inst2 B (var 0) (Syn.shift y)) (count g (Syn.shift J) (Syn.shift z) (var 0)) *
      pw (inst2 A (var 0) (Syn.shift y)) (Syn.shift d)) trivial N).mpr (by
      simpa only [Fm.subst_eq,PTm.subst_mul,pw,subst_ap2,subst_count,subst_inst2,Syn.subst_var,
        Syn.inst_zero,Syn.subst_inst_shift] using rows)
  ipra_derive [all,bounded := boundedInto_iff.mpr fit,a := mapped_product_eq num,b := mapped_product_eq den]
  ipra_rw [a,b]
  exact product_ratio_eq_of_counts A B g N J y z d bounded all

#print axioms mapped_product_eq
#print axioms mapped_ratio_eq

end LeanProofs.IPRA.Foundations.NaturalHistogram

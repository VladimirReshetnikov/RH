import IPRADerivations.Foundations.GeneratedModels.HistogramProductIdentity

/-! # Repeating a selected product a fixed number of times

The source list is unordered. Each row points to a selected target
of the same size. Only selected targets need a count certificate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.WeightedSelection

open_ipra
open GeneratedModels (theory mem_neg_iff)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count mapped_ratio_eq)

structure repeats (M : PRAModel) (x : M.V) (V U S h : PTm 2) (I N z y n : PTm 1) : Prop where
  fit : ∀ i, lt i I ∈ theory M x → lt (inst2 h i z) N ∈ theory M x
  hit : ∀ i, lt i I ∈ theory M x → selected M x S (inst2 h i z) y
  size : ∀ i, lt i I ∈ theory M x → (inst2 V i z ≐ inst2 U (inst2 h i z) y) ∈ theory M x
  copies : ∀ j, lt j N ∈ theory M x → selected M x S j y → (count h I z j ≐ n) ∈ theory M x

variable {M : PRAModel} {x : M.V} {U V S h : PTm 2} {I N z y n : PTm 1}

theorem repeats.identity (r : repeats M x V U S h I N z y n) :
    (weight V zero I z * pw (denominator U N y) n ≐
      denominator V I z * pw (weight U S N y) n) ∈ theory M x := by
  refine mapped_ratio_eq r.fit ?_ ?_ ?_
  · intro i hi
    simp only [factor,base,inst2,PTm.subst_add,PTm.subst_succ,PTm.subst_zero,subst_eqb]
    ipra_derive [eq := r.size i hi,hit := r.hit i hi]
    exact congrAdd (congrSucc eq) ((eqb_of_eq (.eqRefl zero)).eqTrans (eqb_of_eq hit).eqSymm)
  · intro i hi
    simp only [base,inst2,PTm.subst_succ]
    exact ipra_fact [eq := r.size i hi] => congrSucc eq
  · intro j hj
    by_cases hit : selected M x S j y
    · ipra_derive [eq := r.copies j hj hit]
      ipra_rw* [eq] using [pw]
      exact mul_comm _ _
    · have neutral : (inst2 (factor U S) j y ≐ inst2 (base U) j y) ∈ theory M x := by
        simp only [factor,inst2,PTm.subst_add,subst_eqb,PTm.subst_zero]
        ipra_derive [miss := mem_neg_iff.mpr hit]
        exact (congrAdd (.eqRefl _) (eqb_of_ne miss)).eqTrans (add_zero _)
      ipra_derive [neutral]
      ipra_rw* [neutral] using [pw]

#print axioms repeats.identity

end LeanProofs.IPRA.Foundations.WeightedSelection

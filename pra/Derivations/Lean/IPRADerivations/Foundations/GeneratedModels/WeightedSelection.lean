import IPRADerivations.Core.MultiSums
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Products over selected rows with a common denominator

A test selects a row by returning zero. Every row has a positive
denominator d. Its factor is (d+1)/d when selected and d/d otherwise.
For example d = p−1 gives the Euler factor at p. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.WeightedSelection

open_ipra
open GeneratedModels (theory mem_neg_iff)
open GeneratedModels.TermHull (bounded_iff)
open ModelCompleteness (PRAModel)

def base (U : PTm 2) : PTm 2 := succ U
def factor (U F : PTm 2) : PTm 2 := base U + eqb F zero
def denominator (U : PTm 2) (N z : PTm 1) := ap2 (prodF (base U)) N z
def weight (U F : PTm 2) (N z : PTm 1) := ap2 (prodF (factor U F)) N z

variable {D : PRAModel} {x : D.V} {N z i : PTm 1} {F G : PTm 2}

def selected (D : PRAModel) (x : D.V) (F : PTm 2) (i z : PTm 1) : Prop :=
  (inst2 F i z ≐ zero) ∈ theory D x

theorem product_le (h : ∀ i, lt i N ∈ theory D x →
    le (inst2 F i z) (inst2 G i z) ∈ theory D x) :
    le (ap2 (prodF F) N z) (ap2 (prodF G) N z) ∈ theory D x := by
  have all := (bounded_iff D x (le (inst2 F (var 0) (Syn.shift z))
    (inst2 G (var 0) (Syn.shift z))) trivial N).mpr (by
      simpa only [subst_le,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h)
  exact ipra_fact [all] => prod_le_bounded F G z z N all

theorem product_pair_le {H K : PTm 2}
    (h : ∀ i, lt i N ∈ theory D x →
      le (inst2 F i z * inst2 G i z) (inst2 H i z * inst2 K i z) ∈ theory D x) :
    le (ap2 (prodF F) N z * ap2 (prodF G) N z)
      (ap2 (prodF H) N z * ap2 (prodF K) N z) ∈ theory D x := by
  have b := product_le (F := F*G) (G := H*K) (D := D) (x := x) (N := N) (z := z) (by
    simpa only [inst2,PTm.subst_mul] using h)
  ipra_derive [b]
  exact le_congr (prod_mul_body F G N z) (prod_mul_body H K N z) b

variable (U : PTm 2)

theorem factor_le (h : selected D x F i z → selected D x G i z) :
    le (inst2 (factor U F) i z) (inst2 (factor U G) i z) ∈ theory D x := by
  simp only [factor,inst2,PTm.subst_add,subst_eqb,ConciseIPRA.PTm.subst_zero]
  unfold selected at h
  by_cases hf : (inst2 F i z ≐ zero) ∈ theory D x
  · ipra_derive [hf,hg := h hf]
    exact add_le_add_left _ (le_congr (eqb_of_eq hf).eqSymm (eqb_of_eq hg).eqSymm (le_refl one))
  · ipra_derive [miss := mem_neg_iff.mpr hf]
    exact add_le_add_left _ (le_congr (eqb_of_ne miss).eqSymm (.eqRefl _) (zero_le _))

theorem weight_le (h : ∀ i, lt i N ∈ theory D x →
    selected D x F i z → selected D x G i z) :
    le (weight U F N z) (weight U G N z) ∈ theory D x :=
  product_le fun i hi => factor_le U (h i hi)

theorem denominator_le (F : PTm 2) (N z : PTm 1) :
    le (denominator U N z) (weight U F N z) ∈ theory D x := by
  apply product_le
  intro i _
  simp only [factor,inst2,PTm.subst_add]
  ipra_derive []
  exact le_add_right _ _

theorem positive (N z : PTm 1) : le one (denominator U N z) ∈ theory D x := by
  ipra_derive []
  refine prod_one_le_bounded (base U) z N ?_
  ipra_enter [_hi]
  simp only [base,inst2,ConciseIPRA.PTm.subst_succ]
  exact Common.one_le_succ _

#print axioms product_le
#print axioms product_pair_le
#print axioms factor_le
#print axioms weight_le
#print axioms denominator_le
#print axioms positive

end LeanProofs.IPRA.Foundations.WeightedSelection

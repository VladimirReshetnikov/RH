import IPRADerivations.Algebra.FiniteAlgebra.TranslationRepresentatives

/-! # Coset labels agree exactly on related kernel entries -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {F G : PTm 2} {B i j : PTm 1}

theorem Subgroup.related_of_label (s : Subgroup M x p G B) (l : Group M x p)
    (hi : lt i p.size ∈ theory M x) (hj : lt j p.size ∈ theory M x)
    (e : (read F i ≐ p.e) ∈ theory M x) (f : (read F j ≐ p.e) ∈ theory M x)
    (eq : (read (p.cosetLabels F G B) j ≐ read (p.cosetLabels F G B) i) ∈ theory M x) :
    Related M x p G B i j := by
  obtain ⟨a,ri⟩ := s.label_spec l hi e
  obtain ⟨_,k,hk,rj⟩ := s.label_spec l hj f
  refine (ri.symm l s (coset_row a).1).trans ⟨k,hk,?_⟩ l s hi
  ipra_derive [eq,rj]
  have rows := congrInst2 (p.cosetRows F G B) eq.eqSymm (.eqRefl (var 0))
  exact (congrInst3 p.op rows (.eqRefl (read G k)) (.eqRefl (var 0))).eqTrans rj

theorem Subgroup.label_of_related (s : Subgroup M x p G B) (l : Group M x p)
    (hi : lt i p.size ∈ theory M x) (hj : lt j p.size ∈ theory M x)
    (e : (read F i ≐ p.e) ∈ theory M x) (f : (read F j ≐ p.e) ∈ theory M x)
    (r : Related M x p G B i j) :
    (read (p.cosetLabels F G B) j ≐ read (p.cosetLabels F G B) i) ∈ theory M x := by
  obtain ⟨a,ri⟩ := s.label_spec l hi e
  obtain ⟨b,rj⟩ := s.label_spec l hj f
  have h := ri.trans r l s (coset_row a).1
  exact s.row_unique l b a (rj.trans (h.symm l s (coset_row a).1) l s (coset_row b).1)

#print axioms Subgroup.related_of_label
#print axioms Subgroup.label_of_related

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

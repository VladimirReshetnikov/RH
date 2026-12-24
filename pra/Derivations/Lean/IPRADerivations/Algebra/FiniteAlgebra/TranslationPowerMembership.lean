import IPRADerivations.Algebra.FiniteAlgebra.TranslationExtension
import IPRADerivations.Algebra.FiniteAlgebra.TranslationPowerReduction

/-! # Membership in the extension of an image by powers -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {F J : PTm 2}
variable {g n t u i : PTm 1}

theorem NormCycle.member (h : NormCycle M x p F J g n) (l : Group M x p)
    (f : Hom M x p F) (ht : lt t n ∈ theory M x) :
    ∃ i, lt i (n * p.size) ∈ theory M x ∧
      (read (p.extension F J) i ≐ read J t) ∈ theory M x := by
  obtain ⟨j,hj,e⟩ := extension_row (J := J) l f (fun {r} _ => h.into r) ht l.identity
  refine ⟨j,hj,?_⟩
  ipra_derive [e,id := f.identity l,r := l.right (h.into t)]
  exact e.eqTrans ((congrInst3 p.op (.eqRefl _) id (.eqRefl (var 0))).eqTrans r)

theorem NormCycle.contains (h : NormCycle M x p F J g n) (l : Group M x p)
    (f : Hom M x p F) (hu : lt u p.size ∈ theory M x) :
    ∃ i, lt i (n * p.size) ∈ theory M x ∧
      (read (p.extension F J) i ≐ read F u) ∈ theory M x := by
  have hz : lt zero n ∈ theory M x := h.positive
  obtain ⟨j,hj,e⟩ := extension_row (J := J) l f (fun {r} _ => h.into r) hz hu
  refine ⟨j,hj,?_⟩
  ipra_derive [e,start := h.start,r := l.left (f.into hu)]
  exact e.eqTrans ((congrInst3 p.op start (.eqRefl _) (.eqRefl (var 0))).eqTrans r)

theorem NormCycle.into_extension (h : NormCycle M x p F J g n) (l : Group M x p)
    (f : Hom M x p F) (hi : lt i (n * p.size) ∈ theory M x) :
    lt (read (p.extension F J) i) p.size ∈ theory M x := by
  obtain ⟨t,u,_,hu,e⟩ := extension_cases (J := J) l f (fun {r} _ => h.into r) hi
  ipra_derive [e,bound := l.closed (h.into t) (f.into hu)]
  exact lt_congr e.eqSymm (.eqRefl _) bound

#print axioms NormCycle.member
#print axioms NormCycle.contains
#print axioms NormCycle.into_extension

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

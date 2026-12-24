import IPRADerivations.Algebra.FiniteAlgebra.TranslationProductExchange
import IPRADerivations.Core.Chain

/-! # Multiplicativity of the change between an endomorphism and the identity -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {A G : PTm 2} {i g : PTm 1}

theorem Group.change_hom (l : Group M x p) (h : Hom M x p A)
    (into : ∀ {i}, lt i p.size ∈ theory M x → lt (read G i) p.size ∈ theory M x)
    (eq : ∀ {i}, lt i p.size ∈ theory M x → (p.mul (read G i) i ≐ read A i) ∈ theory M x) :
    Hom M x p G := by
  refine ⟨into,?_⟩
  intro i j hi hj
  have hij := l.closed hi hj
  refine l.cancel (into hij) (l.closed (into hi) (into hj)) hij ?_
  ipra_derive [c := eq hij,m := h.map hi hj,a := eq hi,b := eq hj,
    swap := l.exchange (into hi) hi (into hj) hj]
  exact ipra_chain [c,m,congrInst3 p.op a.eqSymm b.eqSymm (.eqRefl (var 0)),swap]

theorem Group.change_fixed (l : Group M x p) (hi : lt i p.size ∈ theory M x)
    (hg : lt g p.size ∈ theory M x) (e : (p.mul g i ≐ i) ∈ theory M x) :
    (g ≐ p.e) ∈ theory M x := by
  refine l.cancel hg l.identity hi ?_
  ipra_derive [e,u := l.left hi]
  exact e.eqTrans u.eqSymm

#print axioms Group.change_hom
#print axioms Group.change_fixed

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

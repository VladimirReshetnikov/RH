import IPRADerivations.Algebra.FiniteAlgebra.TranslationPowerReduction
import IPRADerivations.Core.OffsetOrder

/-! # Complementary exponents modulo the image of an endomorphism -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff)

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {F J : PTm 2} {g n i : PTm 1}

theorem NormCycle.complement (h : NormCycle M x p F J g n) (l : Group M x p)
    (f : Hom M x p F) (hi : lt i n ∈ theory M x) :
    ∃ t u, lt t n ∈ theory M x ∧ lt u p.size ∈ theory M x ∧
      (p.mul (read J i) (read J t) ≐ read F u) ∈ theory M x := by
  have cases : (lt zero i ⋎ (zero ≐ i)) ∈ theory M x := by
    ipra_derive []
    exact lt_or_eq_of_le (zero_le i)
  rcases mem_or_iff.mp cases with pos | eq
  · refine ⟨monus n i,g,?_,h.valid,?_⟩
    · ipra_derive [hi,pos]
      exact Order.monus_lt_of_le_of_lt_add (le_of_lt hi)
        (lt_congr (add_zero n) (add_comm n i) (Order.add_lt_add_left n pos))
    · ipra_derive [hi,a := h.toPowers.add l h.valid i (monus n i),e := h.period]
      exact ipra_chain [← a,congrInst2 J (eq_add_of_le (le_of_lt hi)).eqSymm (.eqRefl (var 0)),e]
  · refine ⟨zero,p.e,h.positive,l.identity,?_⟩
    ipra_derive [eq,z := h.start,e := f.identity l,u := l.right l.identity]
    have zi := (congrInst2 J eq.eqSymm (.eqRefl (var 0))).eqTrans z
    exact ipra_chain [congrInst3 p.op zi z (.eqRefl (var 0)),u,← e]

#print axioms NormCycle.complement

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

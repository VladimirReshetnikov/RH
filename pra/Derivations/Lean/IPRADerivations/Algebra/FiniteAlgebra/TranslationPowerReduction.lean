import IPRADerivations.Algebra.FiniteAlgebra.TranslationPowers
import IPRADerivations.Core.OffsetOrder

/-! # Reducing products of the first n powers modulo an endomorphism image -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {F G H J : PTm 2}
variable {a b i j k r s u v w B c n g t : PTm 1}

/-- Powers of g through a positive index n with gⁿ = F(g). -/
structure NormCycle (M : PRAModel) (x : M.V) (p : TranslationTable) (F J : PTm 2)
    (g n : PTm 1) : Prop extends Powers M x p J g where
  positive : le one n ∈ theory M x
  valid : lt g p.size ∈ theory M x
  period : (read J n ≐ read F g) ∈ theory M x

theorem NormCycle.reduce (h : NormCycle M x p F J g n) (l : Group M x p) (f : Hom M x p F)
    (hi : lt i n ∈ theory M x) (hj : lt j n ∈ theory M x) :
    ∃ r u, lt r n ∈ theory M x ∧ lt u p.size ∈ theory M x ∧
      (p.mul (read J i) (read J j) ≐ p.mul (read J r) (read F u)) ∈ theory M x := by
  have a := h.toPowers.add l h.valid i j
  have cases : (lt (i + j) n ⋎ le n (i + j)) ∈ theory M x := by
    ipra_derive []
    exact lt_or_le _ _
  rcases mem_or_iff.mp cases with low | high
  · refine ⟨i + j,p.e,low,l.identity,?_⟩
    ipra_derive [a,b := l.right (h.into (i + j)),c := f.identity l]
    exact ipra_chain [← a,← b,congrInst3 p.op (.eqRefl _) c.eqSymm (.eqRefl (var 0))]
  let r := monus (i + j) n
  have small : lt r n ∈ theory M x := by
    ipra_derive [high,hi,hj]
    apply Order.monus_lt_of_le_of_lt_add high
    exact lt_of_lt_of_le (Order.add_lt_add_left i hj) (add_le_add_right n (le_of_lt hi))
  refine ⟨r,g,small,h.valid,?_⟩
  ipra_derive [high,a,b := h.toPowers.add l h.valid r n,c := h.period]
  have e := (eq_add_of_le high).eqTrans (add_comm n r)
  exact ipra_chain [← a,congrInst2 J e (.eqRefl (var 0)),b,
    congrInst3 p.op (.eqRefl _) c (.eqRefl (var 0))]

#print axioms NormCycle.reduce

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

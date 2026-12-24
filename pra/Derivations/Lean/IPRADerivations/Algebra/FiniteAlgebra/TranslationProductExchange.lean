import IPRADerivations.Algebra.FiniteAlgebra.TranslationCosets

/-! # Exchanging factors in a bounded commutative group table -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {a b c d : PTm 1}

theorem Group.left_comm (l : Group M x p) (ha : lt a p.size ∈ theory M x)
    (hb : lt b p.size ∈ theory M x) (hc : lt c p.size ∈ theory M x) :
    (p.mul a (p.mul b c) ≐ p.mul b (p.mul a c)) ∈ theory M x := by
  ipra_derive [u := l.assoc ha hb hc, v := l.comm ha hb, w := l.assoc hb ha hc]
  exact u.eqSymm.eqTrans ((congrInst3 p.op v (.eqRefl c) (.eqRefl (var 0))).eqTrans w)

theorem Group.exchange (l : Group M x p) (ha : lt a p.size ∈ theory M x)
    (hb : lt b p.size ∈ theory M x) (hc : lt c p.size ∈ theory M x)
    (hd : lt d p.size ∈ theory M x) :
    (p.mul (p.mul a b) (p.mul c d) ≐ p.mul (p.mul a c) (p.mul b d)) ∈ theory M x := by
  ipra_derive [u := l.assoc ha hb (l.closed hc hd), v := l.left_comm hb hc hd,
    w := l.assoc ha hc (l.closed hb hd)]
  exact u.eqTrans ((congrInst3 p.op (.eqRefl a) v (.eqRefl (var 0))).eqTrans w.eqSymm)

#print axioms Group.left_comm
#print axioms Group.exchange

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

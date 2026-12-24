import IPRADerivations.Algebra.FiniteAlgebra.TranslationCosets
import IPRADerivations.Core.Chain

/-! # Cancellation and division from inverses in a commutative table -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

theorem group_of_inverse {M : PRAModel} {x : M.V} {p : TranslationTable}
    (identity : lt p.e p.size ∈ theory M x)
    (closed : ∀ {a b}, lt a p.size ∈ theory M x → lt b p.size ∈ theory M x →
      lt (p.mul a b) p.size ∈ theory M x)
    (left : ∀ {a}, lt a p.size ∈ theory M x → (p.mul p.e a ≐ a) ∈ theory M x)
    (assoc : ∀ {a b c}, lt a p.size ∈ theory M x → lt b p.size ∈ theory M x →
      lt c p.size ∈ theory M x → (p.mul (p.mul a b) c ≐ p.mul a (p.mul b c)) ∈ theory M x)
    (comm : ∀ {a b}, lt a p.size ∈ theory M x → lt b p.size ∈ theory M x →
      (p.mul a b ≐ p.mul b a) ∈ theory M x)
    (inverse : ∀ {i}, lt i p.size ∈ theory M x →
      ∃ j, lt j p.size ∈ theory M x ∧ (p.mul i j ≐ p.e) ∈ theory M x) : Group M x p := by
  have undo {i j a : PTm 1} (hi : lt i p.size ∈ theory M x) (hj : lt j p.size ∈ theory M x)
      (e : (p.mul i j ≐ p.e) ∈ theory M x) (ha : lt a p.size ∈ theory M x) :
      (p.mul i (p.mul j a) ≐ a) ∈ theory M x := by
    ipra_derive [t := assoc hi hj ha,e,u := left ha]
    exact ipra_chain [← t,congrInst3 p.op e (.eqRefl a) (.eqRefl (var 0)),u]
  have cancel_left {a b i : PTm 1} (ha : lt a p.size ∈ theory M x)
      (hb : lt b p.size ∈ theory M x) (hi : lt i p.size ∈ theory M x)
      (eq : (p.mul i a ≐ p.mul i b) ∈ theory M x) : (a ≐ b) ∈ theory M x := by
    obtain ⟨j,hj,e⟩ := inverse hi
    have rev := ipra_fact [t := comm hj hi,e] => t.eqTrans e
    ipra_derive [u := undo hj hi rev ha,v := undo hj hi rev hb,eq]
    exact ipra_chain [← u,congrInst3 p.op (.eqRefl j) eq (.eqRefl (var 0)),v]
  refine ⟨⟨identity,closed,left,?_,?_,cancel_left,?_⟩,assoc,comm⟩
  · intro a ha
    exact ipra_fact [t := comm ha identity,u := left ha] => t.eqTrans u
  · intro a b i ha hb hi eq
    apply cancel_left ha hb hi
    ipra_derive [u := comm hi ha,eq,v := comm hb hi]
    exact ipra_chain [u,eq,v]
  · intro a b ha hb
    obtain ⟨j,hj,e⟩ := inverse ha
    exact ⟨p.mul j b,closed hj hb,undo ha hj e hb⟩

#print axioms group_of_inverse

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

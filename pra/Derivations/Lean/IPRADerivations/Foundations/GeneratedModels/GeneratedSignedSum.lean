import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.GeneratedModels.TermInduction
import IPRADerivations.Foundations.SignedSums

/-! # Monotonicity of signed sums at a model point

A failure of the bounded comparison has a counterexample named by a term.
Thus comparisons at named indices suffice at any point. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)

theorem sum_zle_model {D : PRAModel} {x : D.V} (f g : ZB) (N y : PTm 1)
    (h : ∀ p : PTm 1, lt p N ∈ theory D x → zle (f.val p y) (g.val p y) ∈ theory D x) :
    zle (f.sum N y) (g.sum N y) ∈ theory D x := by
  have rows := TermHull.bounded D x
    (zle (f.val (var 0) (Syn.shift y)) (g.val (var 0) (Syn.shift y)))
    (by unfold zle; exact le_QF _ _) N (by
      simp only [ZT.subst_zle, ZB.subst_val, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]
      exact h)
  exact of_derivation (ipra_uses [rows]) (ZB.sum_zle f g y N Prf.hyp0)

#print axioms sum_zle_model

end LeanProofs.IPRA.Foundations.GeneratedModels

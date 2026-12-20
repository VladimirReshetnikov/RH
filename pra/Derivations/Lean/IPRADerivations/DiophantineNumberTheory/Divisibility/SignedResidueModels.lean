import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedResidue
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! Congruence of signed sums at a model point follows from termwise
congruence at every named index below the bound. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded)

theorem sum_congruence_model {M : PRAModel} {x : M.V} (f g : ZB) (q N y z : PTm 1)
    (hq : le one q ∈ theory M x)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x → dvd q (zabs (f.val i y-g.val i z)) ∈ theory M x) :
    dvd q (zabs (f.sum N y-g.sum N z)) ∈ theory M x := by
  have terms : Fm.all (lt (var 0) (Syn.shift N) ⟶ dvd (Syn.shift q)
      (zabs (f.val (var 0) (Syn.shift y) - g.val (var 0) (Syn.shift z)))) ∈ theory M x := by
    refine bounded M x _ ?_ N ?_
    · exact trivial
    simp only [dvd,rem,Fm.subst_eq,subst_ap2,subst_zabs,ZT.subst_sub,ZB.subst_val,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,PTm.subst_zero]
    exact h
  exact of_derivation (ipra_uses [hq, terms]) (signed_sum_congruence f g q N y z Prf.hyp0 Prf.hyp1)

#print axioms sum_congruence_model

end LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility

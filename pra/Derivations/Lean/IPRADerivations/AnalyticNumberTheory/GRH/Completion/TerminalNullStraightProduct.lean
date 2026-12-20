import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullStraightPrograms

/-! Bounded equality of retained evaluations and local basis expansions
gives equality of the corresponding products in the lifted ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def retainedProduct (H w : PTm 1) :=
  liftedProduct (a.retainedBody H w) a.p a.degree a.S H a.Q (var 0 : PTm 1)

def straightProduct (H w : PTm 1) :=
  liftedProduct (a.straightBody H w) a.p a.degree a.S H a.Q (var 0 : PTm 1)

theorem whole_word (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (H w : PTm 1) (fit : a.fullFits w ∈ theory M x) :
    (a.retainedProduct H w ≐ a.straightProduct H w) ∈ theory M x := by
  have point : Fm.all (lt (var 0) (Syn.shift a.Q) ⟶
      inst2 (a.retainedBody H w) (var 0) (Syn.shift (var 0 : PTm 1)) ≐
        inst2 (a.straightBody H w) (var 0) (Syn.shift (var 0 : PTm 1))) ∈ theory M x := by
    apply bounded
    · exact True.intro
    simp only [Fm.subst_eq, subst_inst2, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]
    intro s hs
    rw [retained_body_at, straight_body_at]
    exact a.retained_at_site hp ok H s _ hs (of_derivation (ipra_uses [fit, hs])
      (retained_digit a.Q a.fullBase a.records w s Prf.hyp0 Prf.hyp1))
  apply of_derivation (ipra_uses [point])
  exact HeckeColengthResidueAlgebra.product_fold_congr_bounded
    (a.retainedBody H w) (a.straightBody H w) _ _ _ _ _ _ _ Prf.hyp0

#print axioms whole_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

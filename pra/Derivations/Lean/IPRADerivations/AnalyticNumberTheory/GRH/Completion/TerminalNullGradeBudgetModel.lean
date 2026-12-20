import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetSum
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! Bounds on individual entries of a grade ledger give a budget at any
point of a PRA model. Bounded search suffices to check the local inequalities. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded)
local notation "ctx" => LeanProofs.IPRA.Foundations.MaximalContexts.item

open MinorSource (records degree)
open MinorAxis (setup)
open TerminalFillingTraceLabelCounts (degreeCounts)

variable {M : PRAModel} {v : M.V}

theorem allowance_in_model (f g : PTm 2) (N C x y k : PTm 1)
    (h : ∀ j : PTm 1, lt j k ∈ theory M v →
      le (inst2 g j y) (TerminalJetChain.charge C (inst2 f j x) N) ∈ theory M v) :
    allowance f g N C x y k ∈ theory M v := by
  unfold allowance
  refine bounded M v _ (le_QF _ _) k ?_
  simpa only [subst_le, TerminalJetChain.subst_charge, subst_inst2, Syn.subst_inst_shift,
    Syn.subst_var, Syn.inst_zero] using h

theorem ledger_in_model (f g : PTm 2) (N C x y k : PTm 1)
    (h : ∀ j : PTm 1, lt j k ∈ theory M v →
      le (inst2 g j y) (TerminalJetChain.charge C (inst2 f j x) N) ∈ theory M v) :
    le (ap2 (sumF g) k y) (TerminalJetChain.charge C (ledger f N x k) N) ∈ theory M v :=
  of_derivation (ipra_uses [allowance_in_model f g N C x y k h])
    (le_ledger f g N C x y k Prf.hyp0)

variable (a : FamilyNetwork 1)

theorem ledger_budget_in_model (f g : PTm 2)
    (x y k E V G C m b W D I e w : PTm 1)
    (hb : le b a.N ∈ theory M v)
    (shape : setup (records a.records E V G C m a.Q b) a.records a.Q ∈ theory M v)
    (support : live (records a.records E V G C m a.Q b) a.records a.Q b e ∈ theory M v)
    (num : enough (histogram a V) a.counts a.Q a.N ∈ theory M v)
    (hw : le (filling a W V) w ∈ theory M v)
    (paid : ∀ j : PTm 1, lt j k ∈ theory M v → le (inst2 g j y)
      (TerminalJetChain.charge (labels a b W D I) (inst2 f j x) (slotCount a.Q b)) ∈ theory M v)
    (used : inside (ledger f (slotCount a.Q b) x k) (degreeCounts
        (succ (degree (records a.records E V G C m a.Q b) a.records a.Q)) e (slotCount a.Q b))
      (slotCount a.Q b) ∈ theory M v) :
    le (ap2 (sumF g) k y) (I * a.cost + (pw a.p a.J * D) * w) ∈ theory M v := by
  have h := allowance_in_model f g _ _ _ _ _ paid
  have u := ipra_uses [hb, shape, support, num, hw, h, used]
  exact of_derivation u (ledger_budget a f g x y k E V G C m b W D I e w
    (ctx u 0) (ctx u 1) (ctx u 2) (ctx u 3) (ctx u 4) (ctx u 5) (ctx u 6))

#print axioms allowance_in_model
#print axioms ledger_in_model
#print axioms ledger_budget_in_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

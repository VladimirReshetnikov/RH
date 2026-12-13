import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetUsage

/-! The charge of a finite list of exponent vectors is the sum of
their individual charges. This also covers nested products. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingKronecker (mergeCounts subst_mergeCounts merged_counts_at zeroCounts subst_zeroCounts
  weighted_counts_merge weighted_counts_zero)
open TerminalJetChain (charge_weights labelWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def initial : PTm 1 := zeroCounts (fstT (var 0))

def append (f : PTm 2) : PTm 3 :=
  mergeCounts (var 1) (inst2 f (var 0) (sndT (var 2))) (fstT (var 2))

def ledger (f : PTm 2) (N x k : PTm n) :=
  ap2 (rec2 initial (append f)) k (pairT N x)
ipra_subst ledger

theorem ledger_zero (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ledger f N x zero ≐ zeroCounts N := by
  refine (rec2_zero initial (append f) (pairT N x)).eqTrans ?_
  ipra_eval [initial,subst_zeroCounts]

theorem ledger_succ (f : PTm 2) (N x k : PTm n) :
    Γ ⊢[PRAAx] ledger f N x (succ k) ≐
      mergeCounts (ledger f N x k) (inst2 f k x) N := by
  refine (rec2_succ initial (append f) k (pairT N x)).eqTrans ?_
  ipra_eval [append,subst_mergeCounts,subst_inst2]
  change Γ ⊢[PRAAx] mergeCounts (ledger f N x k) (inst2 f k (sndT (pairT N x))) N ≐ _
  ipra_rw [congrInst2 f (.eqRefl k) (snd_pair N x)] using [subst_mergeCounts]

def assess (f : PTm 2) : PTm 2 :=
  let u := sndT (var 1)
  TerminalJetChain.charge (fstT u) (inst2 f (var 0) (sndT u)) (fstT (var 1))

def params (N C x : PTm n) := pairT N (pairT C x)
ipra_subst params

theorem assess_at (f : PTm 2) (N C x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (assess f) i (params N C x) ≐
      TerminalJetChain.charge C (inst2 f i x) N := by
  ipra_eval [assess,params,TerminalJetChain.subst_charge,subst_inst2]
  change Γ ⊢[PRAAx] TerminalJetChain.charge C (inst2 f i (sndT (sndT (pairT N (pairT C x))))) N ≐ _
  ipra_rw [snd_pair,snd_pair] using [TerminalJetChain.subst_charge,subst_inst2]

theorem charge_ledger (f : PTm 2) (N C x k : PTm n) :
    Γ ⊢[PRAAx] TerminalJetChain.charge C (ledger f N x k) N ≐
      ap2 (sumF (assess f)) k (params N C x) := by
  ipra_induct_upto k using [TerminalJetChain.subst_charge,subst_ledger,subst_ap2,subst_params]
  · ipra_rw [ledger_zero,charge_empty,sum_zero] using [TerminalJetChain.subst_charge]
  · ipra_step [ih,_hi] using [TerminalJetChain.subst_charge,subst_ledger,subst_ap2,subst_params]
    ipra_rw [ledger_succ,charge_merge,sum_succ',assess_at,ih] using [TerminalJetChain.subst_charge]

#print axioms ledger_zero
#print axioms ledger_succ
#print axioms assess_at
#print axioms charge_ledger

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

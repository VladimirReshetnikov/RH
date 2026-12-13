import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetLedger

/-! A sequence of local grades can spend the entries of a live
coefficient at most once. Any unused exponents are harmless. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorSource (records degree)
open MinorAxis (setup)
open TerminalFillingTraceLabelCounts (degreeCounts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inside (A B N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (entry (Syn.shift A) (var 0)) (entry (Syn.shift B) (var 0)))
ipra_subst inside [Syn.subst_shift,Syn.shift_subst]

theorem inside_of_eq (A B N : PTm n) (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] inside A B N := by
  unfold inside
  ipra_enter [_hi] with [e] using [subst_entry]
  exact le_congr (entry_congr e.eqSymm (.eqRefl _)) (.eqRefl _) (le_refl _)

theorem inside_charge (C A B N : PTm n) (h : Γ ⊢[PRAAx] inside A B N) :
    Γ ⊢[PRAAx] le (TerminalJetChain.charge C A N) (TerminalJetChain.charge C B N) := by
  apply sum_le_params
  ipra_enter [hi] using [subst_pairT]
  exact le_congr (TerminalJetChain.charge_at _ _ _).eqSymm
    (TerminalJetChain.charge_at _ _ _).eqSymm (mul_le_mul_left _ (h.allOpen.wk.impE hi))

def allowance (f g : PTm 2) (N C x y m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    le (inst2 g (var 0) (Syn.shift y)) (TerminalJetChain.charge (Syn.shift C)
      (inst2 f (var 0) (Syn.shift x)) (Syn.shift N)))
ipra_subst allowance [Syn.subst_shift,Syn.shift_subst,TerminalJetChain.subst_charge]

theorem le_ledger (f g : PTm 2) (N C x y m : PTm n)
    (h : Γ ⊢[PRAAx] allowance f g N C x y m) :
    Γ ⊢[PRAAx] le (ap2 (sumF g) m y) (TerminalJetChain.charge C (ledger f N x m) N) := by
  refine le_congr (.eqRefl _) (charge_ledger _ _ _ _ _).eqSymm ?_
  apply sum_le_params
  ipra_enter [hi] using [subst_params]
  exact le_congr (.eqRefl _) (assess_at _ _ _ _ _).eqSymm (h.allOpen.wk.impE hi)

variable (a : FamilyNetwork n)

theorem ledger_budget (f g : PTm 2) (x y k E V G C m b W D I e w : PTm n)
    (hb : Γ ⊢[PRAAx] le b a.N)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C m a.Q b) a.records a.Q)
    (support : Γ ⊢[PRAAx] live (records a.records E V G C m a.Q b) a.records a.Q b e)
    (num : Γ ⊢[PRAAx] enough (histogram a V) a.counts a.Q a.N)
    (hw : Γ ⊢[PRAAx] le (filling a W V) w)
    (paid : Γ ⊢[PRAAx] allowance f g (slotCount a.Q b) (labels a b W D I) x y k)
    (used : Γ ⊢[PRAAx] inside (ledger f (slotCount a.Q b) x k) (degreeCounts
        (succ (degree (records a.records E V G C m a.Q b) a.records a.Q)) e (slotCount a.Q b))
      (slotCount a.Q b)) :
    Γ ⊢[PRAAx] le (ap2 (sumF g) k y) (I * a.cost + (pw a.p a.J * D) * w) :=
  le_trans (le_ledger f g _ _ _ _ _ paid) (le_trans (inside_charge _ _ _ _ used)
    (live_bound a E V G C m b W D I e hb shape support num w hw))

#print axioms inside_of_eq
#print axioms inside_charge
#print axioms le_ledger
#print axioms ledger_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

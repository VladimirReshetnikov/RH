import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetMixed

/-! Expand the source half of a mixed record. Each exponent in
the height and ordinal table is attached to its actual column slot. -/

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

def fibreData (Q b s h i A : PTm n) := pairT (pairT Q b) (pairT (pairT s h) (pairT i A))
ipra_subst fibreData

def fibreBody : PTm 2 :=
  let a := fstT (var 1)
  let c := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  pointPowers (slotCount (fstT a) (sndT a))
    (index (sndT a) (fstT c) (sndT c) (var 0) (fstT d)) (entry (sndT d) (var 0))

def fibre (Q b s h i A : PTm n) :=
  ledger fibreBody (slotCount Q b) (fibreData Q b s h i A) (succ h)
ipra_subst fibre [subst_slotCount]

theorem fibre_at (Q b s h i A k : PTm n) :
    Γ ⊢[PRAAx] inst2 fibreBody k (fibreData Q b s h i A) ≐
      pointPowers (slotCount Q b) (index b s h k i) (entry A k) := by
  ipra_eval [fibreBody,fibreData,subst_pointPowers,subst_slotCount,subst_index,subst_entry]

def patternData (Q b s i C : PTm n) := pairT (pairT Q b) (pairT s (pairT i C))
ipra_subst patternData

def patternBody : PTm 2 :=
  let a := fstT (var 1)
  let c := sndT (var 1)
  let d := sndT c
  fibre (fstT a) (sndT a) (fstT c) (var 0) (fstT d) (entry (sndT d) (succ (var 0)))

def pattern (Q b s i C N : PTm n) :=
  ledger patternBody (slotCount Q b) (patternData Q b s i C) N
ipra_subst pattern [subst_slotCount]

theorem pattern_at (Q b s i C h : PTm n) :
    Γ ⊢[PRAAx] inst2 patternBody h (patternData Q b s i C) ≐
      fibre Q b s h i (entry C (succ h)) := by
  ipra_eval [patternBody,patternData,subst_fibre,subst_entry]

def mixed (Q b s t i C N g j : PTm n) :=
  mergeCounts (pattern Q b s i C N)
    (pointPowers (slotCount Q b) (index b t g j i) one) (slotCount Q b)
ipra_subst mixed [subst_slotCount]

#print axioms fibre_at
#print axioms pattern_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

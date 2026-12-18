import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorAddresses
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorCalibration
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexScheduledConstants

/-! # Check only the original addresses before calibration

The partner dictionary exchanges the two halves of the doubled
coefficient list. Extending the dictionary across the later basis
and ratio entries cannot move an address out of this prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length extendByIdentity
  subst_extendByIdentity extend_before)
open RationalAddressScale (inRange_mono)
open RationalAddressMap (preservesRange)

namespace TerminalLatticeSample.Pairing

variable {n : ℕ} {Γ : List (Fm PTm n)} {A L m F C T : PTm n}

theorem dictionary_preserves (ha : Γ ⊢[PRAAx] A ≐ expanded F C L m)
    (ht : Γ ⊢[PRAAx] le (length A) T) :
    Γ ⊢[PRAAx] preservesRange A
      (redirect (pairT T zero) (extendByIdentity (dictionary L) (length A) (succ T))) := by
  unfold preservesRange
  ipra_enter [hj] with [ha,ht] using [subst_expanded,subst_length,subst_get,subst_redirect,
    subst_extendByIdentity,subst_dictionary]
  have hit := Order.lt_succ_of_le (le_trans (le_of_lt hj) ht)
  have read := read_dictionary (W := pairT (Syn.shift T) zero)
    (extendByIdentity (dictionary (Syn.shift L)) (length (Syn.shift A)) (succ (Syn.shift T)))
    (lt_congr (.eqRefl _) (congrSucc (fst_pair _ _)).eqSymm hit)
  have e := dictionary_entry ha hj
  exact lt_congr (read.eqTrans ((extend_before _ hit hj).eqTrans e.andE₁)).eqSymm (.eqRefl _) e.andE₂

end TerminalLatticeSample.Pairing

namespace SpreadRamifiedIndex.RegularWitness

open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLatticeSample (auxiliaryRange primaryRange reflected_auxiliary_range reflected_primary)
open TerminalLatticeSample.Pairing (expanded dictionary_preserves expanded_size)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D U C : PTm 1)

def originalAddresses :=
  let a := w.orbit.profile
  let L := w.frame.cut
  auxiliaryRange L a.original a.classes a.coordinates a.columns a.group (w.orbit.selectedRank S t D) ⋏
  primaryRange L a.original a.classes a.coordinates a.group a.support

theorem calibrated_addresses
    (ranks : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (h : Γ ⊢[PRAAx] w.originalAddresses S t D) :
    Γ ⊢[PRAAx] (w.calibrated S t D U C).orbit.addressTests S t D := by
  let b := w.withPartners C
  let a := w.orbit.profile
  let r := w.orbit.selectedRank S t D
  let L := w.frame.cut
  let A := b.frame.cut
  have e : Γ ⊢[PRAAx] A ≐ expanded a.generator C L a.degree := .eqRefl _
  have inc : Γ ⊢[PRAAx] le (length L) (length A) :=
    le_congr (.eqRefl _) ((congrFst e).eqTrans (expanded_size _ _ _ _)).eqSymm (le_add_right _ _)
  have ht : Γ ⊢[PRAAx] le (length A) (b.mirrorSize S t D) :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  have ok := dictionary_preserves e ht
  have aux : Γ ⊢[PRAAx] auxiliaryRange A a.original a.classes a.coordinates a.columns a.group r :=
    .andI (inRange_mono inc h.andE₁.andE₁) (inRange_mono inc h.andE₁.andE₂)
  have pri : Γ ⊢[PRAAx] primaryRange A a.original a.classes a.coordinates a.group a.support :=
    .andI (inRange_mono inc h.andE₂.andE₁) (inRange_mono inc h.andE₂.andE₂)
  exact .andI (.andI (reflected_auxiliary_range a.support ok ranks.andE₂ aux) aux)
    (.andI (reflected_primary ok ranks.andE₁ ranks.andE₂ pri) pri)

#print axioms calibrated_addresses

end SpreadRamifiedIndex.RegularWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH

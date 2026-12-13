import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceWidth

/-! Concatenate two prefixes of prescribed widths. Their original buffers
need not have been stored at minimal length. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length append subst_append
  append_left append_right append_length empty subst_empty empty_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def part (A r : PTm n) := sequence (entry (var 1) (var 0)) r A
ipra_subst part

theorem part_at (A r i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (part A r) i ≐ entry A i := by
  refine (sequence_decode _ hi).eqTrans ?_
  ipra_eval [subst_entry]

theorem part_length (A r : PTm n) : Γ ⊢[PRAAx] length (part A r) ≐ r :=
  LeanProofs.IPRA.Foundations.MasterCertificate.sequence_length _ _ _

def join (A r B s : PTm n) := append (part A r) (part B s)
ipra_subst join

theorem join_left (A r B s i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (join A r B s) i ≐ entry A i :=
  (append_left (lt_congr (.eqRefl i) (part_length A r).eqSymm hi)).eqTrans (part_at A r i hi)

theorem join_right (A r B s i : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] entry (join A r B s) (r+i) ≐ entry B i :=
  (entry_congr (.eqRefl _) (congrAdd (part_length A r).eqSymm (.eqRefl i))).eqTrans
    ((append_right (lt_congr (.eqRefl i) (part_length B s).eqSymm hi)).eqTrans (part_at B s i hi))

#print axioms part_at
#print axioms part_length
#print axioms join_left
#print axioms join_right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

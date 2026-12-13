import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceAddresses

/-! Build the source inputs directly from a list of local label tables
and selector lists. Each block reads its own global address. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorAxis (inputs subst_inputs fields_at)
open MinorSite (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def repeatSite (s r : PTm n) := sequence (var 1) r s
ipra_subst repeatSite

theorem repeat_belongs (s r : PTm n) : Γ ⊢[PRAAx] belongs (repeatSite s r) s r := by
  unfold belongs
  ipra_enter [hi] using [subst_repeatSite]
  refine (sequence_decode (var 1) hi).eqTrans ?_
  ipra_eval []

def record (D E V G C m Q N s : PTm n) :=
  inputs zero (entry E s) G C m Q N (repeatSite s (count D s)) (entry V s)
ipra_subst record

def recordBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  record (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT (fstT b)) (sndT (fstT b)) (fstT (sndT b)) (sndT (sndT b)) (var 0)

def records (D E V G C m Q N : PTm n) :=
  sequence recordBody Q (pairT (pairT (pairT D E) (pairT V G)) (pairT (pairT C m) (pairT Q N)))
ipra_subst records

theorem record_at (D E V G C m Q N s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (records D E V G C m Q N) s ≐ record D E V G C m Q N s := by
  refine (sequence_decode recordBody hs).eqTrans ?_
  ipra_eval [recordBody,subst_record]

#print axioms repeat_belongs
#print axioms record_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

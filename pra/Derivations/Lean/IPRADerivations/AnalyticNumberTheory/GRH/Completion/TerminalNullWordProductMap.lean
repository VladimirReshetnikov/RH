import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffAll

/-! Apply a coefficient function to every occurrence in a list of prime power blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def occurrence (T i v : PTm n) := entry (entry T i) v
ipra_subst occurrence

def applyEntry (f : PTm 2) : PTm 2 :=
  inst2 f (entry (fstT (var 1)) (var 0)) (sndT (var 1))

def applied (f : PTm 2) : PTm 2 :=
  let p := fstT (fstT (var 1))
  let J := sndT (fstT (var 1))
  let T := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  sequence (applyEntry f) (pw p (entry J (var 0))) (pairT (entry T (var 0)) x)

def mapBlocks (f : PTm 2) (p J T m x : PTm n) :=
  sequence (applied f) m (pairT (pairT p J) (pairT T x))
ipra_subst mapBlocks

theorem map_row (f : PTm 2) (p J T m x i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (mapBlocks f p J T m x) i ≐
      sequence (applyEntry f) (pw p (entry J i)) (pairT (entry T i) x) := by
  refine (sequence_decode (applied f) hi).eqTrans ?_
  ipra_eval [applied,subst_sequence,subst_entry]

theorem map_occurrence (f : PTm 2) (p J T m x i v : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hv : Γ ⊢[PRAAx] lt v (pw p (entry J i))) :
    Γ ⊢[PRAAx] occurrence (mapBlocks f p J T m x) i v ≐ inst2 f (occurrence T i v) x := by
  refine (entry_congr (map_row f p J T m x i hi) (.eqRefl _)).eqTrans
    ((sequence_decode _ hv).eqTrans ?_)
  unfold applyEntry occurrence
  rw [inst2]
  simp only [subst_inst2,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_inst2,subst_entry]

#print axioms map_row
#print axioms map_occurrence

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

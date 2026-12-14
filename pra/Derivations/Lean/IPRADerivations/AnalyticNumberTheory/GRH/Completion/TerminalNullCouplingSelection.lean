import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingGamma
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffSelected

/-! Choose the actual polynomial at every edge of a finite list, allowing repetitions. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)
open TerminalFillingKronecker (labelRange subst_labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selectionData (p F S H M d N Q b m E U A : PTm n) :=
  pairT (pairT (pairT (pairT p F) (pairT S H)) (pairT (pairT M d) (pairT N Q)))
    (pairT (pairT (pairT b m) (pairT E U)) A)
ipra_subst selectionData

def selectionBody : PTm 2 :=
  let u := fstT (fstT (var 1))
  let v := sndT (fstT (var 1))
  let w := fstT (sndT (var 1))
  let e := entry (sndT (sndT (var 1))) (var 0)
  let p := fstT (fstT u)
  coupledSeries p (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT (fstT v)) (sndT (fstT v)) (fstT (sndT v)) (sndT (sndT v))
    (fstT (fstT w)) (sndT (fstT w)) (entry (sndT (sndT w)) e) (pw p (entry (fstT (sndT w)) e))

def selectedSeries (p F S H M d N Q b m E U A L : PTm n) :=
  sequence selectionBody L (selectionData p F S H M d N Q b m E U A)
ipra_subst selectedSeries [subst_sequence,subst_selectionData]

theorem selected_series_at (p F S H M d N Q b m E U A L i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i L) :
    let e := entry A i
    Γ ⊢[PRAAx] entry (selectedSeries p F S H M d N Q b m E U A L) i ≐
      coupledSeries p F S H M d N Q b m (entry U e) (pw p (entry E e)) := by
  dsimp only
  refine (sequence_decode selectionBody hi).eqTrans ?_
  ipra_eval [selectionBody,selectionData,subst_coupledSeries,subst_entry]

theorem selected_edge_lt (A L r i : PTm n) (h : Γ ⊢[PRAAx] labelRange A L r)
    (hi : Γ ⊢[PRAAx] lt i L) : Γ ⊢[PRAAx] lt (entry A i) r := by
  ipra_elim h at i with [hi] using [labelRange,subst_entry]

#print axioms selected_series_at
#print axioms selected_edge_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

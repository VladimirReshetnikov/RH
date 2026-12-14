import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingGamma

/-! Evaluate the routed coupling selected at each position of the exponential product. -/

set_option autoImplicit false
set_option maxHeartbeats 1260000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gammaInput (p F S H X Q b m E U A : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H))
    (pairT (pairT (pairT X Q) (pairT b m)) (pairT (pairT E U) A))
ipra_subst gammaInput

def gammaChoiceBody : PTm 2 :=
  let u := fstT (var 1)
  let v := fstT (sndT (var 1))
  let w := sndT (sndT (var 1))
  let e := entry (sndT w) (var 0)
  let p := fstT (fstT u)
  gammaValue p (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT (fstT v)) (sndT (fstT v)) (fstT (sndT v)) (sndT (sndT v))
    (entry (sndT (fstT w)) e) (pw p (entry (fstT (fstT w)) e))

def selectedValues (p F S H X Q b m E U A L : PTm n) :=
  sequence gammaChoiceBody L (gammaInput p F S H X Q b m E U A)
ipra_subst selectedValues [subst_sequence,subst_gammaInput]

theorem selected_value_at (p F S H X Q b m E U A L i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i L) :
    let e := entry A i
    Γ ⊢[PRAAx] entry (selectedValues p F S H X Q b m E U A L) i ≐
      gammaValue p F S H X Q b m (entry U e) (pw p (entry E e)) := by
  dsimp only
  refine (sequence_decode gammaChoiceBody hi).eqTrans ?_
  ipra_eval [gammaChoiceBody,gammaInput,subst_gammaValue,subst_entry]

#print axioms selected_value_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

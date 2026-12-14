import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffAll

/-! Compute a row of the original coupling directly from the two matched coordinates of a lifted assignment. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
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

def sourcePair (p F S H X b m s t r k a : PTm n) :=
  liftMul p F S H (liftPower p F S H (entry X (address b m s r a)) k)
    (entry X (address b m t r a))
ipra_subst sourcePair [subst_liftMul,subst_liftPower,subst_entry,subst_address]

def sourcePairData (p F S H X b m s t r k l : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H)) (pairT (pairT (pairT X b) (pairT m s)) (pairT (pairT t r) (pairT k l)))
ipra_subst sourcePairData

def sourcePairBody : PTm 2 :=
  let u := fstT (var 1)
  let v := fstT (sndT (var 1))
  let w := sndT (sndT (var 1))
  entry (sourcePair (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT (fstT v)) (sndT (fstT v)) (fstT (sndT v)) (sndT (sndT v))
    (fstT (fstT w)) (sndT (fstT w)) (fstT (sndT w)) (var 0)) (sndT (sndT w))

def sourceRow (p F S H X b m s t r k l : PTm n) :=
  ap2 (sumF sourcePairBody) m (sourcePairData p F S H X b m s t r k l)
ipra_subst sourceRow

theorem source_pair_at (p F S H X b m s t r k l a : PTm n) :
    Γ ⊢[PRAAx] inst2 sourcePairBody a (sourcePairData p F S H X b m s t r k l) ≐
      entry (sourcePair p F S H X b m s t r k a) l := by
  ipra_eval [sourcePairBody,sourcePairData,subst_sourcePair,subst_entry]

#print axioms source_pair_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

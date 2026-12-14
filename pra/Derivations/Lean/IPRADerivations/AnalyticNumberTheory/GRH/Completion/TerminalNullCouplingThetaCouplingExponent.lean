import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCouplingRow

/-! Compute the finite sum of the powered couplings in the monic quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def xiPowerBody : PTm 2 :=
  let data := var 1
  let a := fstT (fstT data)
  let u := sndT (fstT data)
  let c := sndT (sndT data)
  let f := sndT c
  jetSum xiEdgeBody (fstT f) (sndT f)
    (FiniteSeries.wordBlock (sndT a) (volume (fstT u) (fstT (sndT u)) (sndT (sndT u))))
    (sndT (fstT c)) (pairT (var 0) data)

theorem xi_power_at (p d Q b m E T Λ q F r j : PTm n) :
    Γ ⊢[PRAAx] inst2 xiPowerBody j (xiWordData p d Q b m E T Λ q F r) ≐
      xiWordRow p d Q b m E T Λ q F r j := by
  unfold xiWordRow
  ipra_eval [xiPowerBody,xiWordData,subst_jetSum,subst_wordBlock,subst_volume]

/-- The outer digit j ranges over 0,...,d-1 and the inner digit over
the r routed edges. Terms with degree greater than d are zero. -/
def xiWords (p d Q b m E T Λ q F r : PTm n) :=
  jetSum xiPowerBody q F (FiniteSeries.wordBlock d (volume Q b m)) d
    (xiWordData p d Q b m E T Λ q F r)
ipra_subst xiWords [subst_jetSum,subst_wordBlock,subst_volume,subst_xiWordData]

theorem xi_words_low (p d Q b m E T B Λ q F r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] routes T B Q r) :
    Γ ⊢[PRAAx] wordLow d (volume Q b m) q F (xiWords p d Q b m E T Λ q F r) two := by
  refine word_low_sum _ _ _ _ _ _ _ _ ?_
  unfold wordFamilyLow
  ipra_enter [_hj] with [hp,perm] using
    [subst_prime,subst_routes,subst_wordLow,subst_volume,subst_xiWordData,subst_inst2]
  ipra_rw [xi_power_at] using [subst_wordLow]
  exact xi_word_row_low _ _ _ _ _ _ _ _ _ _ _ _ _ hp perm

#print axioms xi_power_at
#print axioms xi_words_low

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

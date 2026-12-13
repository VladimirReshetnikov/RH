import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentMonomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentFit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentRadix

/-! On the radix of the actual family, every input code in range is
sent to its literal coordinate scaled by p^J, followed by multiplication
by the fixed twist. This is exact even before passing to residues. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open MinorLift (transform)
open TerminalFillingKronecker (labelRange)
open TerminalFillingTraceLabelCounts (degreeCounts)
open HeckeColengthResidueUnitSearch (coordinateVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {Δ : List (Fm PTm 1)} (a : FamilyNetwork 1)

theorem network_value (H k l b e : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p)
    (h : Δ ⊢[PRAAx] labelRange (degreeCounts b e a.Q) a.Q (pw a.p a.spacing)) :
    Δ ⊢[PRAAx] moment (transform a H k l) a.degree a.Q (succ (MinorLift.horizon a)) b e ≐
      visibleNat (entry (liftMul a.p a.degree a.S H (a.commonFactor H k)
        (coordinateVector a.degree (bandIndex a.p a.J a.spacing (degreeCounts b e a.Q) a.Q))) l) := by
  have hU : Δ ⊢[PRAAx] le a.degree (succ (MinorLift.horizon a)) :=
    le_trans (le_add_right _ _) (le_succ_self _)
  have pos := le_trans Common.one_le_two hp.andE₁
  have fit := band_limit a.p a.J a.spacing _ a.Q pos h
  exact monomial_value a.p a.degree a.S H a.Q (a.commonFactor H k) l a.J a.spacing _ b e hp hU
    (within_of_fit _ _ _ _ _ _ _ _ pos hU (fits_of_total _ _ _ _ _ _ fit)) fit

theorem network_code (H k l e : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (he : Δ ⊢[PRAAx] lt e (pw (pw a.p a.spacing) a.Q)) :
    Δ ⊢[PRAAx] moment (transform a H k l) a.degree a.Q (succ (MinorLift.horizon a))
        (pw a.p a.spacing) e ≐
      visibleNat (entry (liftMul a.p a.degree a.S H (a.commonFactor H k)
        (coordinateVector a.degree (pw a.p a.J * e))) l) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  refine (network_value a H k l (pw a.p a.spacing) e hp
    (degree_digit_range _ _ _ (pw_one_le pos _))).eqTrans ?_
  exact visible_congr (entry_congr (HeckeColengthResidueAlgebra.product_congr _ _ _ (.eqRefl _)
    (monomial_congr _ (band_code _ _ _ _ _ pos he))) (.eqRefl _))

#print axioms network_value
#print axioms network_code

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeDyadicNorm

/-! # The last lift pays every dyadic jet

The jet lengths increase with the lift number. The harmonic mesh,
factorial denominator and period stay fixed, so increasing the lift
can only increase the required number of binary digits. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.FlatRows

open_ipra
open LeanProofs.IPRA.Analysis.RationalCofactorMinorBounds (factorial_mono)
open LeanProofs.IPRA.Foundations.BinaryRatio (powerDigits subst_powerDigits power_mono)
open FinalLevelPlaceCount (fullCount)
open HarmonicDyadic (harmonic_log_numerator_mono)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (atIndex at_index indexed index_lt Scale)
open TerminalGainArchScaledJet (jet)

variable {Γ : List (Fm PTm 1)}

def lastDigits (s : Inputs) (x : PTm 1) (S : Scale) (u b w Y M L V E m : PTm 1) :=
  let T := S.U*S.F
  let f := fullCount s.leftModulus x
  let r := auxiliaryRank x
  powerDigits T (normExponent T f (Y*jetPrice u f b w m r (clamped r) M L E V))

theorem exponent_mono (T u f b w r Y M L E V j k : PTm 1) (h : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] le (normExponent T f (Y*jetPrice u f b w j r (clamped r) M L E V))
      (normExponent T f (Y*jetPrice u f b w k r (clamped r) M L E V)) := by
  have cut {a b : PTm 1} (c : PTm 1) (h : Γ ⊢[PRAAx] le a b) :
      Γ ⊢[PRAAx] le (monus a c) (monus b c) :=
    Order.monus_le_of_le_add (le_trans h (Common.le_add_monus b c))
  have price (a : PTm 1) :
      Γ ⊢[PRAAx] le (jet M L E V (lengthAt a j r (clamped r)))
        (jet M L E V (lengthAt a k r (clamped r))) := by
    have len : Γ ⊢[PRAAx] le (lengthAt a j r (clamped r)) (lengthAt a k r (clamped r)) :=
      cut _ (cut _ (add_le_add_right _ (add_le_add_right _
        (add_le_add_left _ (mul_le_mul_right _ h)))))
    exact le_trans (add_le_add_right _ (mul_le_mul_left E
      (harmonic_log_numerator_mono (factorial_mono _ _ len))))
      (add_le_add_left _ (mul_le_mul_right V len))
  exact mul_le_mul_left two (cut _ (add_le_add_right _ (mul_le_mul_left Y
    (le_trans (add_le_add_right _ (mul_le_mul_left u (price b)))
      (add_le_add_left _ (mul_le_mul_left (monus f u) (price w)))))))

theorem last_digits (s : Inputs) (x : PTm 1) (S : Scale) (u b w Y M L V E m : PTm 1)
    (ht : Γ ⊢[PRAAx] le one (S.U*S.F)) :
    indexed Γ m ⊢[PRAAx] le (jetDigits s x S u b w Y M L V E)
      (atIndex (lastDigits s x S u b w Y M L V E m)) := by
  have high : indexed Γ m ⊢[PRAAx] le one (S.index.U*S.index.F) := by
    simpa only [Scale.index,atIndex,scalarAt,subst_le,one,PTm.subst_mul,
      PTm.subst_succ,PTm.subst_zero] using at_index m ht
  simp only [lastDigits,atIndex,scalarAt,subst_powerDigits,normExponent,clamped,
    subst_jetPrice,PTm.subst_monus,PTm.subst_num,PTm.subst_mul,PTm.subst_add,two,one,
    PTm.subst_succ,PTm.subst_zero]
  exact power_mono high (exponent_mono _ _ _ _ _ _ _ _ _ _ _ _ _ (index_lt m))

#print axioms exponent_mono
#print axioms last_digits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.FlatRows

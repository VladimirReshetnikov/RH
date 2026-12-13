import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalSharp
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalMargin

/-! Even away from the special residues the ordinary loss pays for a fixed
number of full lifts. Retain the original totient as well as the logarithm
reserve when counting how many. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open Products (fact)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open TerminalOriginalPrimeLoss (smallNonsplit liftMultiplier ordinary_at small_zero_at_cutoff)
open TerminalStandardTail (valid)
open Primes (prime)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderCofinalPlaces (totalPlaceCount cutoffWithPlaces)
open TerminalGainCofinalSource (data)
open TerminalGainCofinalPlaces (fibre_read)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (fixed_place_ratio radix_room)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalLogReserve (log_reserve)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem paid_lifts (p X Y F a c u L Z b k t : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (gain : Γ ⊢[PRAAx] le (num 3*p*X) (num 8*F*c*a))
    (loss : Γ ⊢[PRAAx] p*Y ≐ num 4*F*(c*u)*a*(L*L)*b)
    (logs : Γ ⊢[PRAAx] le (t*Z) L)
    (small : Γ ⊢[PRAAx] le (two*k) (num 3*u*(t*t)*b)) :
    Γ ⊢[PRAAx] le (k*X*(Z*Z)) Y := by
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_succ two) hp)
  ipra_le 𝔞 (k*(Z*Z))*sl gain + 𝔞 (num 4*F*c*a*(Z*Z))*sl small +
    𝔞 (num 12*F*c*u*a*b)*sl (Common.mul_le_mul logs logs) with 3*natEq loss

theorem paid_lifts_at {Δ : List (Fm PTm 1)} (z : SourceData) (p c u k t : PTm 1)
    (ok : Δ ⊢[PRAAx] valid z (var 0)) (hp : Δ ⊢[PRAAx] prime p)
    (hq : Δ ⊢[PRAAx] le two z.modulus) (read : Δ ⊢[PRAAx] z.conductor ≐ c*z.modulus)
    (slots : Δ ⊢[PRAAx] z.placeCount ≐ c*u)
    (logs : Δ ⊢[PRAAx] le (t*z.baseLogDen) z.baseLogNum)
    (small : Δ ⊢[PRAAx] le (two*k) (num 3*u*(t*t)*liftMultiplier z.lifts p)) :
    Δ ⊢[PRAAx] le (k*inst2 (principal z) p (var 0)*(z.baseLogDen*z.baseLogDen))
      (inst2 z.signed.neg p (var 0)) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have gain := principal_sharp z p (var 0) c hp.andE₁
  have support := small_or_zero z p (var 0) ok hp
  simp only [at_variable] at gain support
  have gain' := gain hq read
  ipra_cases support as [chosen,off] with [slots,logs,small,pos,gain']
  · have h := small_loss z p (var 0) pos
    simp only [at_variable] at h
    have exactLoss := (h chosen).eqTrans
      (congrMul (congrMul (congrMul (congrMul (.eqRefl _) slots) (.eqRefl _)) (.eqRefl _)) (.eqRefl _))
    exact paid_lifts _ _ _ _ _ _ _ _ _ _ _ _ pos gain' exactLoss logs small
  ipra_rw [off.andE₁]
  ipra_le!

theorem cofinal_paid_lifts {Δ : List (Fm PTm 1)} (s : Inputs) (x t B P p : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B)
    (hq : Δ ⊢[PRAAx] le two s.leftModulus) (hp : Δ ⊢[PRAAx] prime p) :
    let z := data s x t B P
    Δ ⊢[PRAAx] le (num 150*num 100*phi s.leftModulus*liftMultiplier z.lifts p*
      inst2 (principal z) p (var 0)*(z.baseLogDen*z.baseLogDen)) (inst2 z.signed.neg p (var 0)) := by
  intro z
  have pr := cofinal_margin s x t B P srcF srcG large hB
  refine paid_lifts_at z p (totalPlaceCount x) (phi s.leftModulus) _ (num 100)
    pr.andE₁ hp hq (fibre_read _ _) (.eqRefl _) pr.andE₂ ?_
  exact le_congr (by ipra_ring) (.eqRefl _) (le_refl _)

#print axioms paid_lifts
#print axioms paid_lifts_at
#print axioms cofinal_paid_lifts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeMultiplicity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStandardTail

/-! A positive required valuation forces the gross numerator to cover the entire source loss and at least one unit of the rounding denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (close Uses)
open TerminalRateAccount (prepend item)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open Primes (prime)
open TerminalGainRounding (floor floor_bounds subst_floor)
open TerminalSourceGain (scale)
open GammaEulerMesh (factorial_positive)
open TerminalIndexEffective (request)
open TerminalStandardTail (valid)

variable {Γ : List (Fm PTm 1)}

theorem floor_threshold (a : ZT 1) (D R C : PTm 1) (hd : Γ ⊢[PRAAx] le one D)
    (positive : Γ ⊢[PRAAx] neg (zle (ZT.ofNat R*floor a D-ZT.ofNat C) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] le (D+a.neg) a.pos := by
  let z := floor a D
  ipra_cases (lt_or_le z.neg z.pos) as [pos,other] with [positive,hd]
  · have hz : lt z.neg z.pos :: Γ ⊢[PRAAx] zle (ZT.ofNat one) z := by
      change _ ⊢[PRAAx] le (one+z.neg) (z.pos+zero)
      ipra_le! with [pos] using [lt]
    have h : lt z.neg z.pos :: Γ ⊢[PRAAx] zle (ZT.ofNat D) a := by
      ipra_zle 𝔞 D*zsl hz + zsl (floor_bounds a D hd).andE₁
    exact le_congr (.eqRefl _) (add_zero _) h
  · have hz : le z.pos z.neg :: Γ ⊢[PRAAx] zle z (ZT.ofNat zero) :=
      le_congr (add_zero _).eqSymm (zero_add _).eqSymm other
    apply Prf.botE _ (positive.impE ?_)
    ipra_zle 𝔞 R*zsl hz + 𝔞 C

variable (s : SourceData) (P τ h r u v p : PTm 1)

theorem threshold (hd : Γ ⊢[PRAAx] le one (scale s))
    (hpos : Γ ⊢[PRAAx] neg (zle (charge s P τ h r u v p) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] le (scale s+inst2 s.signed.neg p (var 0)) (gain s p*(s.baseLogDen*s.baseLogDen)) := by
  have read : s.rounded.val p (var 0) = floor (s.signed.val p (var 0)) (scale s) := by
    have eq : s.rounded.val p (var 0) =
        floor (s.signed.val p (var 0)) (inst2 s.divisor p (var 0)) :=
      subst_floor ![p,var 0] ⟨s.signed.pos,s.signed.neg⟩ s.divisor
    simp only [s.divisor_at,at_variable] at eq
    exact eq
  unfold charge at hpos
  rw [read] at hpos
  have t := floor_threshold _ _ _ _ hd hpos
  change Γ ⊢[PRAAx] le _ (inst2 s.signed.pos p (var 0)) at t
  simp only [s.gain_at,at_variable] at t
  exact t

theorem unit_gain (hf : Γ ⊢[PRAAx] le one s.baseLogDen)
    (hpos : Γ ⊢[PRAAx] neg (zle (charge s P τ h r u v p) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] le (two*Products.fact s.far) (gain s p) := by
  have ff := Common.one_le_mul _ _ hf hf
  have hd : Γ ⊢[PRAAx] le one (scale s) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two (factorial_positive _)) ff
  have b := le_trans (le_add_right _ _) (threshold s P τ h r u v p hd hpos)
  exact Common.mul_cancel_le ff (le_congr (mul_comm _ _) (mul_comm _ _) b)

#print axioms unit_gain
#print axioms floor_threshold
#print axioms threshold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes

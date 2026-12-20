import IPRADerivations.Foundations.SignedFloorOffset
import IPRADerivations.Foundations.MaximalContexts.Order
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeMultiplicity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStandardTail

/-! A positive required valuation forces the gross numerator to cover the entire source loss and at least one unit of the rounding denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory maximal)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open TerminalGainRounding (floor subst_floor)
open TerminalSourceGain (scale)
open GammaEulerMesh (factorial_positive)
open TerminalIndexEffective (request)

theorem positive_iff {M : PRAModel} {x : M.V} (e : ZT 1) :
    lt e.neg e.pos ∈ theory M x ↔ zle e (ZT.ofNat zero) ∉ theory M x :=
  Foundations.MaximalContexts.positive_iff_not_nonpos (maximal M x) e

variable {Γ : List (Fm PTm 1)}

theorem floor_threshold (a : ZT 1) (D R C : PTm 1) (hd : Γ ⊢[PRAAx] le one D)
    (positive : Γ ⊢[PRAAx] neg (zle (ZT.ofNat R*floor a D-ZT.ofNat C) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] le (D+a.neg) a.pos :=
  Foundations.SignedFloor.floor_threshold a D R C hd positive

variable (s : SourceData) (P τ h r u v : PTm 1)

def charge (p : PTm 1) :=
  ZT.ofNat (P*two*r)*s.rounded.val p (var 0) -
    ZT.ofNat (two*request s P τ h p (var 0) +
      u*TerminalIndexTable.row s P one p (var 0) + TerminalIndexTable.row s P v p (var 0))

variable (p : PTm 1)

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

#print axioms positive_iff
#print axioms unit_gain
#print axioms floor_threshold
#print axioms threshold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes

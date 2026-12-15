import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.ShiftReserve
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.OrderMultiplier

/-! Split a scaled valuation allowance exactly and use the remainder to cover
a product with the exponential multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.GradedExponential.OrderSlack

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open RationalPrimeValuation (nonzero)
local notation "ν" => RationalPrimeValuation.value

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slack (V D I t w a : PTm n) := monus (I*t + V*D*w) (V*D*a)
ipra_subst slack

def remaining (V D I m g t w a y : PTm n) :=
  le (V*I*m) (V*g + V*D*y + slack V D I t w a)
ipra_subst remaining

theorem apply_slack (V D I m g t w a y : PTm n)
    (h : Γ ⊢[PRAAx] le (V*D*a) (I*t + V*D*w))
    (raw : Γ ⊢[PRAAx] remaining V D I m g t w a y) :
    Γ ⊢[PRAAx] RawOrder.budget V D I m g t w a y := by
  unfold RawOrder.budget
  unfold remaining slack at raw
  ipra_le sl raw with natEq (eq_add_of_le h)

theorem read_slack (V D I m g t w a y : PTm n)
    (h : Γ ⊢[PRAAx] le (V*D*a) (I*t + V*D*w))
    (pay : Γ ⊢[PRAAx] RawOrder.budget V D I m g t w a y) :
    Γ ⊢[PRAAx] remaining V D I m g t w a y := by
  unfold RawOrder.budget at pay
  unfold remaining slack
  ipra_le sl pay with -natEq (eq_add_of_le h)

/-- Combine a scaled cost estimate and an unscaled estimate with a common allowance. -/
theorem charge_reserve (V D I t c W w l e y : PTm n)
    (cost : Γ ⊢[PRAAx] le (V*D*c) (I*t))
    (charge : Γ ⊢[PRAAx] le W w)
    (raw : Γ ⊢[PRAAx] le (I*l + D*W) (e + D*(w+y))) :
    Γ ⊢[PRAAx] remaining V D I l e t w (c+W) y := by
  refine read_slack _ _ _ _ _ _ _ _ _ (combined_bound _ _ _ _ _ _ _ cost charge) ?_
  unfold RawOrder.budget
  ipra_le 𝔞 V * sl raw + sl cost

theorem covered (p J D I K d l s q r g t w a y R X : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (scale : Γ ⊢[PRAAx] ExponentialScales.scales p D I K)
    (mass : Γ ⊢[PRAAx] zle (ν p R) (ZT.ofNat a))
    (h : Γ ⊢[PRAAx] le (pw p J*D*a) (I*t + pw p J*D*w))
    (degree : Γ ⊢[PRAAx] d ≐ D*s + r)
    (order : Γ ⊢[PRAAx] D*q + r ≐ (p+one)*l + g)
    (raw : Γ ⊢[PRAAx] remaining (pw p J) D I l g t w a y)
    (price : Γ ⊢[PRAAx] nonzero X ⟶ zle (ZT.ofNat y) (ν p X)) :
    Γ ⊢[PRAAx] RationalPrimeDivisibility.covers p (shiftPrice p J D I d w t)
      (RationalArithmetic.multiply (RawOrder.multiplier p l s q) X) R :=
  RawOrder.covered p _ l s q a y R X hp mass
    (RawOrder.rounded_bound p J D I K d l s q r g t w a y hp scale degree order
      (apply_slack _ _ _ _ _ _ _ _ _ h raw)) price

#print axioms apply_slack
#print axioms read_slack
#print axioms charge_reserve
#print axioms covered

end LeanProofs.IPRA.Analysis.GradedExponential.OrderSlack

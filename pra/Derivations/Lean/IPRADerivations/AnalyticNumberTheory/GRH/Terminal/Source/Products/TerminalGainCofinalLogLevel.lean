import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.DyadicLogLower
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCofinalSource

/-! # The squared logarithm in the common prime threshold

The base exponent already has enough room at a far cutoff of two.
The estimate has no upper bound on the conductor and uses no prime
classification or comparison of coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.DyadicLogLower (rounded_log_lower)
open PrimeRemainderAdmissibleMultiple (baseExponent cutoffExponent)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_conductor fixed_scale_separation)
open PrimeRemainderCofinalWeightBase (logDenominator logNumerator)
open PrimeRemainderPairedSourceConfiguration (Inputs)

variable {Γ : List (Fm PTm 1)}

theorem base_log_lower (B D N : PTm 1) (hB : Γ ⊢[PRAAx] le one B)
    (hD : Γ ⊢[PRAAx] le one D) (hN : Γ ⊢[PRAAx] le two N) :
    let F := logDenominator B N
    Γ ⊢[PRAAx] le one F ⋏ le (num 16*F) (logNumerator B D N) := by
  have j : Γ ⊢[PRAAx] le two (cutoffExponent N) :=
    Order.succ_le_succ (one_le_blog_of_two_le hN)
  have six : Γ ⊢[PRAAx] le (num 64) (pw (cutoffExponent N) (num 6)) :=
    le_congr (pw_numeral 2 6) (.eqRefl _) (pw_le_pw (num 6) j)
  refine rounded_log_lower B (D*N) (baseExponent N) (num 16) hB
    (Common.one_le_mul _ _ hD (le_trans Common.one_le_two hN)) ?_
  ipra_le! with [mul_le_mul_left (num 4) six] using [baseExponent]

theorem base_log_level (B D N : PTm 1) (hB : Γ ⊢[PRAAx] le one B)
    (hD : Γ ⊢[PRAAx] le one D) (hN : Γ ⊢[PRAAx] le two N) :
    let F := logDenominator B N
    let A := logNumerator B D N
    Γ ⊢[PRAAx] le one (F*F) ⋏ le (num 11*(F*F)) (A*A) := by
  intro F A
  have h := base_log_lower B D N hB hD hN
  refine .andI (Common.one_le_mul _ _ h.andE₁ h.andE₁)
    (le_trans ?_ (Common.mul_le_mul h.andE₂ h.andE₂))
  ipra_le! using [F]

theorem cofinal_log_level (s : Inputs) (x t B P : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let z := data s x t B P
    let H := z.baseLogDen*z.baseLogDen
    let X := z.baseLogNum*z.baseLogNum
    Γ ⊢[PRAAx] le one H ⋏ le (num 11*H) X := by
  intro z H X
  have hD := (fixed_conductor s x t srcF srcG large).andE₁
  have far := (fixed_scale_separation s x t B srcF srcG large hB).andE₂.andE₁
  have hx : Γ ⊢[PRAAx] le two x :=
    le_trans (by ipra_le!) (geometry s x t B P srcF srcG large hB).andE₁
  have xN : Γ ⊢[PRAAx] le x z.far :=
    le_trans (le_base_pw (Common.one_le_succ (num 999999))) far
  exact base_log_level B z.conductor z.far hB hD (le_trans hx xN)

#print axioms base_log_lower
#print axioms base_log_level
#print axioms cofinal_log_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPriceBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateReading

/-! # A sufficient integer test for a logarithmic upper bound

The ceiling at the preceding numerator leaves one unit for rounding.
The necessary test `fits` uses the ceiling at the target itself.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCeiling

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPositiveRationalLogarithm (source)
open TerminalLiftKernel.Program (spend)
open TerminalRateReading (rate_order)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem under_of_ceiling (A B D : PTm n) (a : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hsrc : Γ ⊢[PRAAx] source A B)
    (h : Γ ⊢[PRAAx] le (A*bottom D (a-ZT.ofNat one)) (top D (a-ZT.ofNat one)*B)) :
    Γ ⊢[PRAAx] under A B D a := by
  have bound := rate_order A B D (a-ZT.ofNat one) hD hsrc (le_congr (.eqRefl _) (mul_comm _ _) h)
  exact spend (a := a-ZT.ofNat one+ZT.ofNat one) hD (.andI hsrc bound) (by ipra_zle 0)

#print axioms under_of_ceiling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCeiling

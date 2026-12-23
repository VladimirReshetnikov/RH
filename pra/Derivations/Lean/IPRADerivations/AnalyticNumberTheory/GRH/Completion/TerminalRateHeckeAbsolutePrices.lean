import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicRootTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFloorRows
import IPRADerivations.Foundations.SignedRoundingReserve

/-! # Use the logarithm of the original rational lift factor

Charge two copies of the squared binary length in the comparison.
The third pays for the root bound, the rounding of both logarithms
and the three rounded inverse rows. No divisibility of the rank
by two is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.ResidualRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedRounding (rounding_reserve)
open RationalLogarithmRate (absolutePrice absolutePrice_under root_prices_of_cap harmonicPrices)
open RationalPrimeValuation (nonzero)
open RationalProductNormalization (rootT rootB)
open SignedPrimeHeight (Scale atIndex realAt total)

variable {Γ : List (Fm PTm 1)} (s : Scale) (P β J Y n v r W : PTm 1)

/-- The finite part is one number, the same at every lift index. -/
def absoluteBudget (y : PTm 1) (B : ZT 1) :=
  let k := two*n
  let H := ZT.ofNat (v*(two*W+r*β)) + ZT.ofNat (v*k)*(ZT.ofNat (num 4*β+Y)-ZT.ofNat J)
  zle (ZT.ofNat (s.U*s.F*P)*absolutePrice y s.K+ZT.ofNat (s.K*s.U)*B) (ZT.ofNat (s.K*s.c)*H)

theorem comparison_of_absolute (f : PTm 2) (e D : PTm 1) (A : ZB)
    (scale : s.K = atIndex D) (power : s.c = atIndex e*P)
    (hd : Γ ⊢[PRAAx] le one s.K) (he : Γ ⊢[PRAAx] le one (atIndex e))
    (hv : Γ ⊢[PRAAx] le one v)
    (room : Γ ⊢[PRAAx] le (s.U*s.F*(num 8+num 3*(two*n))) W) :
    let i := fstT (var 0 : PTm 1)
    let x := sndT (var 0 : PTm 1)
    let y := inst2 f i x
    let a := harmonicPrices (rootT f e) (rootB f e) D
    (Γ ⊢[PRAAx] nonzero y) →
    (Γ ⊢[PRAAx] absoluteBudget s P β J Y n v r W y (total s A)) →
    (Γ ⊢[PRAAx] comparison s β J Y n v (realAt a-ZT.ofNat s.K) A
      (ZT.ofNat (v*(num 3*W+r*β)))) := by
  intro i x y a live pay
  let H := ZT.ofNat (v*(two*W+r*β)) + ZT.ofNat (v*(two*n))*(ZT.ofNat (num 4*β+Y)-ZT.ofNat J)
  have cost : Γ ⊢[PRAAx] zle (ZT.ofNat (atIndex e)*(realAt a-ZT.ofNat s.K))
      (absolutePrice y s.K+ZT.ofNat (atIndex e*(two*s.K+num 6))) := by
    rw [scale] at hd ⊢
    exact root_prices_of_cap f e D i x _ live he hd (absolutePrice_under y _ live hd)
  unfold absoluteBudget at pay
  rw [power] at pay
  have covered := rounding_reserve s.K (s.U*s.F) (atIndex e) P v (two*n) W
    (realAt a-ZT.ofNat s.K) (absolutePrice y s.K) (ZT.ofNat (s.K*s.U)*total s A) H
    hd hv room cost pay
  ipra_zle [comparison,H,power,two] zsl covered

#print axioms comparison_of_absolute

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.ResidualRows

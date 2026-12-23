import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeAbsolutePrices
import IPRADerivations.Core.AlgebraTactics

/-! # Combining the real and finite estimates for the residual rows

In units of W/64 the real bound uses 109 units. Rounding the harmonic
price takes one more, leaving 18 to replace γ by β in the combined
bound. The signed correction J occurs only in the real estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.ResidualRows

open_ipra
open LeanProofs.IPRA.AlgebraTactics (zt_mul_le_cancel_nat_left)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.IntOrder (zabs)
open RationalLogarithmRate (under absolutePrice_le)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open SignedPrimeHeight (Scale)

variable {Γ : List (Fm PTm 1)}

theorem absolute_of_split (s : Scale) (P β γ J Y n v R W y : PTm 1) (B a : ZT 1)
    (hd : Γ ⊢[PRAAx] le one s.K) (hy : Γ ⊢[PRAAx] nonzero y)
    (cap : Γ ⊢[PRAAx] under (zabs (numeratorOf y)) (denominatorOf y) s.K a)
    (pad : Γ ⊢[PRAAx] le (num 192*(s.U*s.F)*P) (s.K*s.c*v*W))
    (gap : Γ ⊢[PRAAx] le (num 32*(R+num 4*(two*n))*γ)
      (num 32*(R+num 4*(two*n))*β+num 9*W))
    (real : Γ ⊢[PRAAx] zle (ZT.ofNat (num 64*(s.U*s.F)*P)*a)
      (ZT.ofNat (s.K*s.c*v)*(ZT.ofNat (num 109*W+num 192*(two*n)*γ)-ZT.ofNat (num 64*(two*n)*J))))
    (finite : Γ ⊢[PRAAx] zle (ZT.ofNat s.U*B)
      (ZT.ofNat (s.c*v*((R+two*n)*γ+two*n*Y)))) :
    Γ ⊢[PRAAx] absoluteBudget s P β J Y n v R W y B := by
  have rounded := absolutePrice_le y s.K a hy hd cap
  unfold absoluteBudget
  apply zt_mul_le_cancel_nat_left (Common.one_le_succ (Γ := Γ) (num 63))
  ipra_zle zsl real + 64*𝔞 (s.U*s.F*P)*zsl rounded + sl pad +
    64*𝔞 s.K*zsl finite + 2*𝔞 (s.K*s.c*v)*sl gap

#print axioms absolute_of_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.ResidualRows

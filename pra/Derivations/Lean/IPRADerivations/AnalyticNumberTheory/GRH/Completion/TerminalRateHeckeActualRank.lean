import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeSplitBudget

/-! # State the two lift estimates with the full rank

The comparison for paired entries uses twice the quotient by two.
Only that coefficient changes when the actual rank is even.
The prime sum and the two powers retain their original scales. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.ResidualRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.IntOrder (zabs)
open RationalLogarithmRate (under)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open SignedPrimeHeight (Scale)

variable {Γ : List (Fm PTm 1)} (s : Scale) (P β γ J Y k v R W y : PTm 1) (B a : ZT 1)

def realEstimate :=
  under (zabs (numeratorOf y)) (denominatorOf y) s.K a ⋏
    zle (ZT.ofNat (num 64*(s.U*s.F)*P)*a)
      (ZT.ofNat (s.K*s.c*v)*(ZT.ofNat (num 109*W+num 192*k*γ)-ZT.ofNat (num 64*k*J)))

def finiteEstimate :=
  zle (ZT.ofNat s.U*B) (ZT.ofNat (s.c*v*((R+k)*γ+k*Y)))

theorem absolute_of_estimates (n : PTm 1)
    (hd : Γ ⊢[PRAAx] le one s.K) (hy : Γ ⊢[PRAAx] nonzero y)
    (even : Γ ⊢[PRAAx] k ≐ two*n)
    (pad : Γ ⊢[PRAAx] le (num 192*(s.U*s.F)*P) (s.K*s.c*v*W))
    (gap : Γ ⊢[PRAAx] le (num 32*(R+num 4*k)*γ)
      (num 32*(R+num 4*k)*β+num 9*W))
    (real : Γ ⊢[PRAAx] realEstimate s P γ J k v W y a)
    (finite : Γ ⊢[PRAAx] finiteEstimate s γ Y k v R B) :
    Γ ⊢[PRAAx] absoluteBudget s P β J Y n v R W y B := by
  have rate := real.andE₂
  unfold finiteEstimate at finite
  ipra_rw [even] at gap
  ipra_rw [even] at rate using [ZT.subst_zle,ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat]
  ipra_rw [even] at finite using [ZT.subst_zle,ZT.subst_mul,ZT.subst_ofNat]
  exact absolute_of_split s P β γ J Y n v R W y B a hd hy real.andE₁ pad gap rate finite

#print axioms absolute_of_estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.ResidualRows

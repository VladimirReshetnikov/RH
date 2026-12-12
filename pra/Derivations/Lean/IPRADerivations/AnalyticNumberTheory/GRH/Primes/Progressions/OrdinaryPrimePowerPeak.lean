import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianPeakReport

/-! The peak beating a crossed entry lies to the right of
the half line. For low height this also bounds the squared
distance to one in units of the squared real coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad ad_sq)
open OrdinaryGaussianRates

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem left_side (D x : PTm n) (bad : Γ ⊢[PRAAx] le (two*x) D) :
    Γ ⊢[PRAAx] le (ad D x*ad D x+x*x) (D*D) := by
  ipra_le 2*𝔞 x*(sl bad+𝔞 x) with natEq (ad_sq (Γ := Γ) D x)

theorem peak_right (T H D x y u v : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (root : Γ ⊢[PRAAx] lt ((num 8*T+one)*D) (num 16*T*u))
    (hy : Γ ⊢[PRAAx] le v (H*D))
    (lead : Γ ⊢[PRAAx] leads (peakScale T H) D x y u v) :
    Γ ⊢[PRAAx] lt D (two*x) := by
  ipra_cases (lt_or_le D (two*x)) as [ok,bad] with [root,hy,lead,hd]
  · exact ok
  have low := left_side D x bad
  refine .botE _ (not_succ_le_self zero _ ?_)
  unfold leads score peakScale at lead
  ipra_le 8*𝔞 T*(sl lead+sl low+(𝔞 H*𝔞 D+𝔞 v)*sl hy+
      𝔞 (ad D u)*𝔞 (ad D u)+𝔞 y*𝔞 y+𝔞 u*𝔞 u)+
    (1+1024*𝔞 T+32*𝔞 T*𝔞 H*𝔞 H)*𝔞 D*(sl root+8*𝔞 T*sl bad)+
    (1+1016*𝔞 T+24*𝔞 T*𝔞 H*𝔞 H)*𝔞 D*𝔞 D+sl hd+
    (1024*𝔞 T+32*𝔞 T*𝔞 H*𝔞 H)*𝔞 D

theorem low_height (D x y : PTm n) (hx : Γ ⊢[PRAAx] le D (two*x))
    (hy : Γ ⊢[PRAAx] le (num 16*y) D) :
    Γ ⊢[PRAAx] le (num 64*(ad D x*ad D x+y*y)) (num 65*x*x) := by
  have e : Γ ⊢[PRAAx] le (num 8*y) x := by
    apply Common.mul_cancel_le Common.one_le_two
    ipra_le sl hx+sl hy
  ipra_le 64*𝔞 D*sl hx+(𝔞 x+8*𝔞 y)*sl e with 64*natEq (ad_sq (Γ := Γ) D x)

#print axioms peak_right
#print axioms low_height

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

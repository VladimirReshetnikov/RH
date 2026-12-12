import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianPeakLoss

/-! A large center loss persists on the whole peak window, including
competitors with essentially the same real coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem loss_gap (C D R V W x y u v : PTm n)
    (h : Γ ⊢[PRAAx] leads C D x y u v)
    (near : Γ ⊢[PRAAx] nearPeak C D R V W x)
    (far : Γ ⊢[PRAAx] le (D*D) (loss C D x y u v*R*R)) :
    Γ ⊢[PRAAx] rateGap C D R V W x y u v := by
  have t := le_congr (.eqRefl _) (loss_identity C D x y u v h).eqSymm (le_refl _)
  unfold score at t
  unfold nearPeak at near
  ipra_rcases near as ⟨lo,hi⟩
  ipra_cases (lt_or_le (R*x) (D+R*u)) as [a,a'] with [lo,hi,far,h,t]
  · ipra_cases (lt_or_le (R*u) (D+R*x)) as [b,b'] with [lo,hi,far,h,t,a]
    · unfold rateGap rateSide
      ipra_cases (le_total u x) as [p,q] with [lo,hi,far,t,a,b]
      · ipra_le 2*𝔞 R*𝔞 R*𝔞 V*sl t+𝔞 R*sl p*sl lo+𝔞 V*(2*sl far+𝔞 D*(sl a+1))
      · ipra_le 2*𝔞 R*𝔞 R*𝔞 V*sl t+𝔞 R*sl q*sl hi+𝔞 V*(2*sl far+𝔞 D*(sl b+1))
    · exact peak_gap C D R V W x y u v h (.andI lo hi) (.orI₂ b')
  · exact peak_gap C D R V W x y u v h (.andI lo hi) (.orI₁ a')

#print axioms loss_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianPeakHeight

/-! Bound the change in the imaginary exponent per unit log scale.
The upper bound H is needed only at the chosen peak. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseSide (C D V W x y v : PTm n) := y*(C*D*W+V*x)+v*V*D

def phaseClose (C D H V W m x y u v : PTm n) :=
  let a := m*phaseSide C D V W x y v
  let b := m*phaseSide C D V W u v y
  let e := (two*C+H+num 3)*D*D*V
  le a (b+e) ⋏ le b (a+e)

theorem near_phase (C D H V W m x y u v : PTm n)
    (hw : Γ ⊢[PRAAx] le W (two*V))
    (hy : Γ ⊢[PRAAx] le y (H*D)) (hu : Γ ⊢[PRAAx] le u (two*D))
    (h : Γ ⊢[PRAAx] closePair D m x u ⋏ closePair D m y v) :
    Γ ⊢[PRAAx] phaseClose C D H V W m x y u v := by
  unfold closePair at h
  ipra_rcases h as ⟨h₁,c,d⟩
  ipra_rcases h₁ as ⟨a,b⟩
  unfold phaseClose phaseSide
  refine .andI ?_ ?_
  · ipra_le 𝔞 y*𝔞 V*sl a+(𝔞 C*𝔞 D*𝔞 W+𝔞 V*𝔞 u)*sl c+𝔞 V*𝔞 D*sl d+
      𝔞 D*𝔞 V*(sl hy+sl hu)+𝔞 C*𝔞 D*𝔞 D*sl hw
  · ipra_le 𝔞 y*𝔞 V*sl b+(𝔞 C*𝔞 D*𝔞 W+𝔞 V*𝔞 u)*sl d+𝔞 V*𝔞 D*sl c+
      𝔞 D*𝔞 V*(sl hy+sl hu)+𝔞 C*𝔞 D*𝔞 D*sl hw

#print axioms near_phase

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

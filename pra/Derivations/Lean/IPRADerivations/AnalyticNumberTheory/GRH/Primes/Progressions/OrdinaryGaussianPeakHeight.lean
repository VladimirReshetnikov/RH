import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianPeakNear

/-! Recover the folded ordinate itself. Spending a square in the
inverse radius makes the bound uniform down to height zero. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad)
open private root_diff from IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianPeakNear

variable {n : ℕ} {Γ : List (Fm PTm n)}

def closePair (D m x y : PTm n) :=
  le (m*x) (m*y+D) ⋏ le (m*y) (m*x+D)

private theorem height_diff (D R E m y v : PTm n)
    (hr : Γ ⊢[PRAAx] le one R) (fit : Γ ⊢[PRAAx] le (E*m*m) R)
    (h : Γ ⊢[PRAAx] le (R*y*y) (R*v*v+E*D*D)) :
    Γ ⊢[PRAAx] le (m*y) (m*v+D) := by
  ipra_cases (le_total y v) as [a,b] with [h,hr,fit]
  · ipra_le 𝔞 m*sl a+𝔞 D
  apply root_diff
  apply Common.mul_cancel_le hr
  ipra_le 𝔞 m*𝔞 m*sl h+𝔞 D*𝔞 D*sl fit+2*𝔞 m*𝔞 m*𝔞 R*𝔞 v*sl b

private theorem narrow (D R m x u : PTm n)
    (hm : Γ ⊢[PRAAx] le m R) (h : Γ ⊢[PRAAx] le (R*x) (R*u+D)) :
    Γ ⊢[PRAAx] le (m*x) (m*u+D) := by
  ipra_cases (le_total x u) as [a,b] with [hm,h]
  · ipra_le 𝔞 m*sl a+𝔞 D
  · ipra_le sl h+sl hm*sl b

theorem near_pair (C D R m x y u v : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (fit : Γ ⊢[PRAAx] le (heightCost C*m*m) R)
    (hx : Γ ⊢[PRAAx] le x (two*D)) (hu : Γ ⊢[PRAAx] le u (two*D))
    (h : Γ ⊢[PRAAx] leads C D x y u v)
    (small : Γ ⊢[PRAAx] le (loss C D x y u v*R*R) (D*D)) :
    Γ ⊢[PRAAx] closePair D m x u ⋏ closePair D m y v := by
  have e : Γ ⊢[PRAAx] le m R := by
    unfold heightCost at fit
    ipra_le sl fit+(2*𝔞 C+10)*𝔞 m*𝔞 m+𝔞 m*sl hm
  have hr := le_trans hm e
  ipra_rcases (near_real C D R x y u v h small) as ⟨a,b⟩
  ipra_rcases (near_height C D R x y u v hr hx hu h small) as ⟨c,d⟩
  exact .andI (.andI (narrow _ _ _ _ _ e a) (narrow _ _ _ _ _ e b))
    (.andI (height_diff _ _ _ _ _ _ hr fit c) (height_diff _ _ _ _ _ _ hr fit d))

#print axioms near_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

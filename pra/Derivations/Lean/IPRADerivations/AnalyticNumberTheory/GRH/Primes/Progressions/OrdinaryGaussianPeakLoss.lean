import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianSelect

/-! Measure the loss at the center on one integer scale, namely
2 C D² times the difference in rates. Its square lower bound also
controls the position of every close competitor. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.Variance (ad_sq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def loss (C D x y u v : PTm n) :=
  monus (score C D x v+two*x*x) (score C D u y+two*x*u)

ipra_subst loss [subst_score]

theorem loss_zero (C D x y : PTm n) :
    Γ ⊢[PRAAx] loss C D x y x y ≐ zero := monus_self _

theorem loss_identity (C D x y u v : PTm n) (h : Γ ⊢[PRAAx] leads C D x y u v) :
    Γ ⊢[PRAAx] score C D x v+two*x*x ≐ score C D u y+two*x*u+loss C D x y u v := by
  apply eq_add_of_le
  ipra_cases (le_total u x) as [a,b] with [h]
  · ipra_le sl h+sl a*sl a
  · ipra_le sl h+sl b*sl b

theorem loss_square (C D x y u v : PTm n) (h : Γ ⊢[PRAAx] leads C D x y u v) :
    Γ ⊢[PRAAx] le (x*x+u*u) (two*x*u+loss C D x y u v) := by
  have t := le_congr (.eqRefl _) (loss_identity C D x y u v h) (le_refl _)
  ipra_le sl t+sl h

/-- At the center the signed difference of the squared ordinates
is determined by the loss and the signed abscissa difference. -/
theorem loss_position (C D x y u v : PTm n) (h : Γ ⊢[PRAAx] leads C D x y u v) :
    let A := two*C*D+num 3*x+u
    Γ ⊢[PRAAx] A*x+two*D*u+v*v ≐ A*u+two*D*x+y*y+loss C D x y u v := by
  intro A
  have t := loss_identity C D x y u v h
  unfold score at t
  unfold A
  ipra_lc natEq t - natEq (ad_sq (Γ := Γ) D x)+natEq (ad_sq (Γ := Γ) D u)

#print axioms loss_zero
#print axioms loss_identity
#print axioms loss_square
#print axioms loss_position

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

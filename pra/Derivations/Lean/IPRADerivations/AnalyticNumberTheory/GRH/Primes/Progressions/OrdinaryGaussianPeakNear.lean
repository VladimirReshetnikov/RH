import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianPeakLoss

/-! Small loss bounds both folded coordinates. The squared ordinate
bound needs no lower bound on the height of the winning point. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem root_diff (D a b : PTm n)
    (h : Γ ⊢[PRAAx] le (a*a+b*b) (two*a*b+D*D)) :
    Γ ⊢[PRAAx] le a (b+D) := by
  ipra_cases (lt_or_le (b+D) a) as [bad,ok] with [h]
  · refine .botE _ (not_succ_le_self zero _ ?_)
    ipra_le sl h+sl bad*(sl bad+2+2*𝔞 D)+2*𝔞 D
  · exact ok

theorem near_real (C D R x y u v : PTm n)
    (h : Γ ⊢[PRAAx] leads C D x y u v)
    (small : Γ ⊢[PRAAx] le (loss C D x y u v*R*R) (D*D)) :
    Γ ⊢[PRAAx] le (R*x) (R*u+D) ⋏ le (R*u) (R*x+D) := by
  have t := loss_square C D x y u v h
  refine .andI ?_ ?_
  · apply root_diff
    ipra_le 𝔞 R*𝔞 R*sl t+sl small
  · apply root_diff
    ipra_le 𝔞 R*𝔞 R*sl t+sl small

def heightCost (C : PTm n) := two*C+num 11

theorem near_height (C D R x y u v : PTm n)
    (hr : Γ ⊢[PRAAx] le one R)
    (hx : Γ ⊢[PRAAx] le x (two*D)) (hu : Γ ⊢[PRAAx] le u (two*D))
    (h : Γ ⊢[PRAAx] leads C D x y u v)
    (small : Γ ⊢[PRAAx] le (loss C D x y u v*R*R) (D*D)) :
    let E := heightCost C*D*D
    Γ ⊢[PRAAx] le (R*y*y) (R*v*v+E) ⋏ le (R*v*v) (R*y*y+E) := by
  intro E
  ipra_rcases (near_real C D R x y u v h small) as ⟨a,b⟩
  have e := loss_position C D x y u v h
  have t := le_congr (.eqRefl _) e (le_refl _)
  have s := le_congr (.eqRefl _) e.eqSymm (le_refl _)
  unfold E heightCost
  refine .andI ?_ ?_
  · ipra_le 𝔞 R*sl s+(2*𝔞 C*𝔞 D+3*𝔞 x+𝔞 u)*sl a+2*𝔞 D*sl b+
      𝔞 D*(3*sl hx+sl hu+𝔞 D)+𝔞 R*𝔞 (loss C D x y u v)
  · ipra_le 𝔞 R*sl t+(2*𝔞 C*𝔞 D+3*𝔞 x+𝔞 u)*sl b+2*𝔞 D*sl a+
      𝔞 D*(3*sl hx+sl hu)+sl small+𝔞 (loss C D x y u v)*𝔞 R*sl hr

#print axioms near_real
#print axioms near_height

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

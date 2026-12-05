import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaCubicWindowPayment

/-! Choose the physical scale from a previously bounded leading
coefficient, then choose the fine clock from the remaining chart
error. Neither budget uses the coarse denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaPhysicalWindowClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
open SignedGammaSharpPhysicalStep (fineFloor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def splitCost (K X : PTm n) : PTm n := num 36*pw (two*two) K*X

/-- The fine mesh can be selected after paying both the chart error
and any previously fixed fine threshold. -/
def fineClock (a T K E extra : PTm n) : PTm n :=
  succ (fineFloor a T+splitCost K E+extra)

theorem fine_clock_guards (a T K E extra : PTm n) :
    let Q := fineClock a T K E extra
    Γ ⊢[PRAAx] le one Q ⋏ le (fineFloor a T) Q ⋏ le (splitCost K E) Q ⋏ le extra Q := by
  intro Q
  let C := splitCost K E
  let F := fineFloor a T
  let L := F+C+extra
  have last : Γ ⊢[PRAAx] le L Q := le_succ_self L
  have base : Γ ⊢[PRAAx] le (F+C) L := le_add_right _ _
  exact .andI (Common.one_le_succ L)
    (.andI (le_trans (le_add_right F C) (le_trans base last))
      (.andI (le_trans (le_add_left C F) (le_trans base last)) (le_trans (le_add_left extra (F+C)) last)))

/-- A uniform leading numerator fixes a sufficient physical scale.
After that choice, the chart error is paid by the independent fine
clock, without introducing a coarse-grid dependence. -/
theorem pay_physical_window_after_leading_bound (a K E Q F H G : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hH : Γ ⊢[PRAAx] le one H) (hG : Γ ⊢[PRAAx] le one G)
    (hleading : Γ ⊢[PRAAx] le (splitCost K F) a)
    (hfine : Γ ⊢[PRAAx] le (splitCost K E) Q) :
    let L := pw a (num 3)*pw (pw a two) K
    let R := pw (two*two) K
    Γ ⊢[PRAAx] le (num 18*((E*H+F*Q)*R)) (((Q*H)*L)*G) := by
  intro L R
  have ht : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_succ one
  have three : Γ ⊢[PRAAx] le one (num 3 : PTm n) := le_trans ht (le_succ_self two)
  have powA : Γ ⊢[PRAAx] a ≐ pw a one :=
    ((pw_succ a zero).eqTrans ((congrMul (pw_zero a) (.eqRefl _)).eqTrans (one_mul _))).eqSymm
  have alc : Γ ⊢[PRAAx] le a (pw a (num 3)) :=
    le_congr powA.eqSymm (.eqRefl _) (pw_le_pw_exp ha three)
  have extension : Γ ⊢[PRAAx] le (pw a (num 3)) L :=
    le_congr (Common.mul_one_right (pw a (num 3))) (.eqRefl _)
      (mul_le_mul_left (pw a (num 3)) (pw_one_le (pw_one_le ha two) K))
  have haL := le_trans alc extension
  have hL := le_trans ha haL
  have lp : Γ ⊢[PRAAx] le L (H*L*G) :=
    le_congr (by ipra_ring) (.eqRefl _)
      (Common.mul_le_mul (mul_le_mul_right L hH) hG)
  have gp : Γ ⊢[PRAAx] le Q (Q*L*G) :=
    le_congr (by ipra_ring) (.eqRefl _)
      (Common.mul_le_mul (mul_le_mul_left Q hL) hG)
  have fine := mul_le_mul_right H (le_trans hfine gp)
  have leading := mul_le_mul_right Q (le_trans hleading (le_trans haL lp))
  have both : Γ ⊢[PRAAx] le (two*(num 18*((E*H+F*Q)*R))) (two*(((Q*H)*L)*G)) :=
    le_congr (by dsimp only [splitCost, R]; ipra_ring) (by ipra_ring) (add_le_add₂ fine leading)
  exact Common.mul_cancel_le ht both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaPhysicalWindowClock

import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeLiteralDirections
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimePhysicalWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaPhysicalWindowClock
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.GaussianDescentClockArithmetic
import IPRADerivations.Core.OrderTactics

/-! Choose a dyadic fine mesh after bounding the scan ratio linearly
in the dyadic exponent. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaDyadicFineClock

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeLiteralDirections (literalError)
open CenteredGeometricPrimePhysicalWindow (linearMassCap)
open GaussianCoefficientNameBounds (unit)
open GaussianDescentClockArithmetic (power_composition)
open SignedGammaNormalizedErrorPayment (kernelCost kernel_cost_at_ratio)
open SignedGammaPhysicalWindowClock (splitCost)
open SignedGammaSharpPhysicalStep (fineFloor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At this explicit exponent a polynomial in the successor of the
exponent fits into one dyadic unit. -/
def dominatingIndex (C e : PTm n) : PTm n :=
  let h := succ (C+e)
  num 4*h*h

theorem polynomial_paid (C e : PTm n) :
    let t := dominatingIndex C e
    Γ ⊢[PRAAx] le (C*pw (succ t) e) (unit t) := by
  intro t
  let h := succ (C+e)
  let v := num 4*h
  have he : Γ ⊢[PRAAx] le (succ e) h := by ipra_le! using [h]
  have hv : Γ ⊢[PRAAx] le h v := by ipra_le! using [v, h]
  have ht : Γ ⊢[PRAAx] le (succ t) (num 4*(succ h*succ h)) := by
    dsimp only [t, dominatingIndex, h]
    ipra_le!
  have square := mul_le_mul_left (num 4)
    (Common.mul_le_mul (RationalClosure.succ_le_two_pow (Γ := Γ) h) (RationalClosure.succ_le_two_pow h))
  have squareRead : Γ ⊢[PRAAx] num 4*(unit h*unit h) ≐ unit (two+(h+h)) :=
    (congrMul (pw_numeral 2 2).eqSymm (pw_add two h h).eqSymm).eqTrans (pw_add two two (h+h)).eqSymm
  have tBound : Γ ⊢[PRAAx] le (succ t) (unit v) := le_trans ht
    (le_trans (le_congr (.eqRefl _) squareRead square) (pw_le_pw_exp (by ipra_pos) (by ipra_le! using [v, h])))
  have cBound : Γ ⊢[PRAAx] le C (unit h) :=
    le_trans (by ipra_le! using [h] : Γ ⊢[PRAAx] le C (succ h)) (RationalClosure.succ_le_two_pow h)
  have pay := Common.mul_le_mul cBound (pw_le_pw e tBound)
  have read : Γ ⊢[PRAAx] unit h*pw (unit v) e ≐ unit (h+v*e) :=
    (congrMul (.eqRefl _) (power_composition two v e)).eqTrans (pw_add two h (v*e)).eqSymm
  have order : Γ ⊢[PRAAx] le (h+v*e) t :=
    le_trans (le_congr (.eqRefl _) ((mul_succ v e).eqTrans (add_comm _ _)).eqSymm
      (add_le_add_right (v*e) hv)) (mul_le_mul_left v he)
  exact le_trans (le_congr (.eqRefl _) read pay) (pw_le_pw_exp (by ipra_pos) order)

private theorem linear_mass_grows_quadratically (A T L C H : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hT : Γ ⊢[PRAAx] le T (H*L)) :
    Γ ⊢[PRAAx] le (linearMassCap A T C) (pw H two*linearMassCap A L C) := by
  have linear : Γ ⊢[PRAAx] le (A*T) (H*(A*L)) := by ipra_le! with [mul_le_mul_left A hT]
  have shifted : Γ ⊢[PRAAx] le (one+A*T) (H*(one+A*L)) := by ipra_le! with [hH, linear]
  have bound := Common.mul_le_mul linear (mul_le_mul_left (num 17+C) shifted)
  unfold linearMassCap
  ipra_le! with [bound, Common.pw_two H]

/-- The literal error from a linearly growing cutoff ratio has a
polynomial bound of degree K+3. -/
theorem literal_error_at_ratio (a K T L E C H : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hT : Γ ⊢[PRAAx] le T (H*L)) :
    let A := pw a (num 3)
    let P := pw H (succ K+two)
    Γ ⊢[PRAAx] le (literalError a K T E (linearMassCap A T C))
      (P*literalError a K L E (linearMassCap A L C)) := by
  intro A P
  let B := two*A
  let M := linearMassCap A L C
  let U := pw B K
  let V := kernelCost L B K
  let F := pw two K*E
  have mass := linear_mass_grows_quadratically A T L C H hH hT
  have geom := kernel_cost_at_ratio T H L B K hT
  have product := Common.mul_le_mul (mul_le_mul_right U mass) geom
  have scale : Γ ⊢[PRAAx] ((pw H two*M)*U)*(pw H (succ K)*V) ≐ P*(M*U*V) :=
    (by ipra_ring : Γ ⊢[PRAAx] _ ≐ (pw H (succ K)*pw H two)*(M*U*V)).eqTrans
      (congrMul (pw_add H (succ K) two).eqSymm (.eqRefl _))
  have hP : Γ ⊢[PRAAx] le one P := by ipra_pos
  have bound := add_le_add₂ (le_congr (.eqRefl _) scale product)
    (le_congr (one_mul F) (.eqRefl _) (mul_le_mul_right F hP))
  exact le_congr (.eqRefl _) (mul_add _ _ _).eqSymm bound

private theorem fine_floor_at_ratio (a T L H : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hT : Γ ⊢[PRAAx] le T (H*L)) :
    Γ ⊢[PRAAx] le (fineFloor a T) (H*fineFloor a L) := by
  let A := pw a (num 3)
  let C := (num 3*A*A)*(two*two)
  let B := two*A
  change Γ ⊢[PRAAx] le (C+T*B) (H*(C+L*B))
  ipra_le! with [mul_le_mul_right C hH, mul_le_mul_right B hT]

def paidFineIndex (a K L E C extra : PTm n) : PTm n :=
  let A := pw a (num 3)
  let F := fineFloor a L
  let G := splitCost K (literalError a K L E (linearMassCap A L C))
  dominatingIndex (F+G+extra) (succ K+two)

/-- One explicit fine denominator pays the original literal moment
error and step floor for every scan ratio below the certified linear
bound. It also accommodates fixed extra thresholds. -/
theorem paid_fine_clock (a K L E C extra T : PTm n) :
    let t := paidFineIndex a K L E C extra
    let Q := unit t
    let A := pw a (num 3)
    (Γ ⊢[PRAAx] le T (succ t*L)) →
    (Γ ⊢[PRAAx] le one Q ⋏ le (fineFloor a T) Q ⋏
      le (splitCost K (literalError a K T E (linearMassCap A T C))) Q ⋏ le extra Q) := by
  intro t Q A scan
  let P := pw (succ t) (succ K+two)
  let F := fineFloor a L
  let G := splitCost K (literalError a K L E (linearMassCap A L C))
  let H := succ t
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos
  have hP : Γ ⊢[PRAAx] le one P := by ipra_pos
  have hHP : Γ ⊢[PRAAx] le H P := le_congr (pw_one H) (.eqRefl _) (pw_le_pw_exp hH (by ipra_pos))
  have whole : Γ ⊢[PRAAx] le ((F+G+extra)*P) Q := polynomial_paid (F+G+extra) (succ K+two)
  have fine := le_trans (fine_floor_at_ratio a T L H hH scan) (mul_le_mul_right F hHP)
  have chart := literal_error_at_ratio a K T L E C H hH scan
  have error : Γ ⊢[PRAAx] le (splitCost K (literalError a K T E (linearMassCap A T C))) (P*G) := by
    dsimp only [G, splitCost]
    ipra_le! with [mul_le_mul_left (num 36*pw (two*two) K) chart]
  exact .andI (by ipra_pos) (.andI (by ipra_le! with [fine, whole])
    (.andI (by ipra_le! with [error, whole]) (by ipra_le! with [mul_le_mul_right extra hP, whole])))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaDyadicFineClock

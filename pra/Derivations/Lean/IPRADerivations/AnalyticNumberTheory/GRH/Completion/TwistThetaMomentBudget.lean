import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMaskedPairs
import IPRADerivations.Foundations.PowerTactics

/-! The two observed pair budgets fit the explicit constant of the
theta second moment, with room for the paid sampling surcharges. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMomentBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianDominantPairAlgebra (radiusPoint)
open TwistSquarePairIndex (pairSize)
open TwistSquarePairReindex (squareRows)
open TwistThetaMaskedPairs (timedRows nonsquareRows timed_split)
open TwistThetaTimedMoment (timedMoment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def squareCost (k : PTm n) : PTm n := num 8*pw (two+two*k) (num 3)+one
def nonsquareCost (k : PTm n) : PTm n := two*succ (two*k)*(num 4*pw (succ (two*k)) two+one)
def totalCost (k : PTm n) : PTm n := num 315*pw (succ (two*k)) (num 3)

/-- The finite sample budgets fit the original moment constant. -/
theorem costs_le (k : PTm n) : Γ ⊢[PRAAx] le (squareCost k+nonsquareCost k) (totalCost k) := by
  let z := succ (two*k)
  let cube := pw z (num 3)
  have zPos := Common.one_le_succ (Γ := Γ) (two*k)
  have cuPos := pw_one_le zPos (num 3)
  have step : Γ ⊢[PRAAx] le (two+two*k) (two*z) := by ipra_le! using [z]
  have raise : Γ ⊢[PRAAx] le (pw (two+two*k) (num 3)) (pw (two*z) (num 3)) := by ipra_pow_le with [step]
  have sq : Γ ⊢[PRAAx] le (pw (two+two*k) (num 3)) (num 8*cube) :=
    le_congr (.eqRefl _) (by ipra_pow_eq using [cube]) raise
  have lin : Γ ⊢[PRAAx] le z cube := by
    have lift : Γ ⊢[PRAAx] le (pw z one) cube := by ipra_pow_le with [zPos] using [cube]
    exact le_congr (pw_one z) (.eqRefl _) lift
  have multiply : Γ ⊢[PRAAx] z*pw z two ≐ cube := by ipra_pow_eq using [cube]
  have expanded : Γ ⊢[PRAAx] nonsquareCost k ≐ num 8*(z*pw z two)+two*z := by
    dsimp only [nonsquareCost, z]
    ipra_ring
  have nonsq := expanded.eqTrans (congrAdd (congrMul (.eqRefl _) multiply) (.eqRefl _))
  unfold squareCost totalCost
  ipra_rw [nonsq]
  ipra_le! with [sq, lin, cuPos] using [cube, z]

/-- Combine both bounds at the same positive time radius. The two
hypotheses concern the literal masked folds of the actual timed moment. -/
theorem timed_moment_bound (f : PTm 2) (N T U V x k M D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (square : Γ ⊢[PRAAx] bounded
      (sum (squareRows (timedRows f)) (pairSize N) (pairT N (pairT N (pairT (radiusPoint U V) (pairT (T*T) x)))))
      (T*T*M*squareCost k) D)
    (nonsquare : Γ ⊢[PRAAx] bounded
      (sum (nonsquareRows (timedRows f)) (pairSize N) (pairT N (pairT N (pairT (radiusPoint U V) (pairT (T*T) x)))))
      (T*T*M*nonsquareCost k) D) :
    Γ ⊢[PRAAx] bounded (timedMoment f N (T*T) U V x) (T*T*M*totalCost k) D := by
  have add := bounded_sum_same _ _ _ _ _ hD square nonsquare
  have pay : Γ ⊢[PRAAx] le (T*T*M*squareCost k+T*T*M*nonsquareCost k) (T*T*M*totalCost k) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (T*T*M) (costs_le (Γ := Γ) k))
  exact bound_congr (timed_split f N (T*T) U V x hN).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ hD hD (mul_le_mul_right D pay) add)

#print axioms costs_le
#print axioms timed_moment_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMomentBudget

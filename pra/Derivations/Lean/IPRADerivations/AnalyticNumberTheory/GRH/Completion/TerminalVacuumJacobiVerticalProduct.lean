import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! Combining the radial and phase remainders retains the radial
sample's norm in the mixed quadratic term. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiVerticalProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_right qone_bounded)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qone)
open MetricTactics (bounded_sum_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A product step with both first-order factors and explicit
scaled remainders in the common denominator. -/
theorem product_step (W W' P P' r i R S C E F M L : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le one L)
    (radial : Γ ⊢[PRAAx] bounded W R S) (phase : Γ ⊢[PRAAx] bounded P C one)
    (phase' : Γ ⊢[PRAAx] bounded P' C one)
    (rUnit : Γ ⊢[PRAAx] bounded r one one) (mixed : Γ ⊢[PRAAx] bounded (qmul r i) M L)
    (radialStep : Γ ⊢[PRAAx] distanceBounded W' (qmul W (qadd qone r)) E (S*L))
    (phaseStep : Γ ⊢[PRAAx] distanceBounded P' (qmul P (qadd qone i)) F L) :
    Γ ⊢[PRAAx] distanceBounded (qmul W' P')
      (qmul (qmul W P) (qadd qone (qadd r i)))
      (C*E+(R*two)*F+(R*C)*M) (S*L) := by
  let A := qmul W (qadd qone r)
  let B := qmul P (qadd qone i)
  let X := qmul W P
  let Y := qmul W' P'
  let Z := qmul X (qadd qone (qadd r i))
  have hSL := Common.one_le_mul _ _ hS hL
  have first := distance_congr (qmul_commutative P' W') (qmul_commutative P' A) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hSL phase' radialStep)
  have A_norm := bounded_product_one_right hS radial
    (bounded_sum_same (le_refl one) qone_bounded rUnit)
  have second := distance_mul_left hS hL A_norm phaseStep
  have X_norm := bounded_product_one_right hS radial phase
  have cross := bounded_product _ _ _ _ _ _ hS hL X_norm mixed
  have third : Γ ⊢[PRAAx] distanceBounded (qmul A B) Z ((R*C)*M) (S*L) :=
    bound_congr (by unfold A B Z X; ipra_gauss_eq) (.eqRefl _) (.eqRefl _) cross
  have joined := distance_triangle_same Y (qmul A P') (qmul A B) _ _ _ hSL first second
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same Y (qmul A B) Z _ _ _ hSL joined third)

#print axioms product_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiVerticalProduct

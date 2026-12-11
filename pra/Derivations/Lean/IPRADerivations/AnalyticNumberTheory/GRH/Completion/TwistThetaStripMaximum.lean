import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripInteriorRecovery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMaximumSchedule
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianPolynomialRectangleMaximum
import IPRADerivations.Core.OrderTactics

/-! # Recovery from the finite maximum on the actual damped strip -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMaximum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalSyntheticBounds (natCode)
open GaussianPolynomialAxialGrowth (bound_of_score_upper)
open GaussianPolynomialRectangleMaximum (interiorCaps boundaryCaps rectangle_score_le)
open TwistThetaStripDampedPolynomial (damped damped_length)
open TwistThetaStripExponentialSchedule (cutoff)
open TwistThetaStripNormalizationSchedule (stripHeight)
open TwistThetaStripGrid (origin denominator width height imaginaryNumerator
  denominator_positive indexed_read node_bound)
open TwistThetaStripInteriorRecovery (commonHarmonicClock recover_at_target)
open TwistThetaStripMaximumSchedule
  (positionalWeight positional_weight_positive meshFloor mesh_step dampedDegree degree_at_least_three height_ge_five)
open RectangularGridIndex (last column row)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A cap on the perturbed boundary score of the stored damped polynomial
extends to every grid point and pays the reciprocal-square bound at a
target node. The mesh condition compares only explicit natural terms. -/
theorem recover_from_maximum (P N S k h p j b V U A B M i : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hS : Γ ⊢[PRAAx] le (pw two k) S)
    (hb : Γ ⊢[PRAAx] le (meshFloor (positionalWeight S k h) V A) b)
    (hU : Γ ⊢[PRAAx] le one U) (hB : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] le (commonHarmonicClock S k) p)
    (hj : Γ ⊢[PRAAx] le (stripHeight S k h) j)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hi : Γ ⊢[PRAAx] le i (last (width b) (height (stripHeight S k h) b)))
    (hx : Γ ⊢[PRAAx] le (num 9*denominator b) (k*column (width b) i))
    (hy : Γ ⊢[PRAAx] le (zabs (imaginaryNumerator (stripHeight S k h) b (row (width b) i)))
      (h*denominator b))
    (inside : Γ ⊢[PRAAx] interiorCaps (damped P N S k h p (cutoff S k h j)) (dampedDegree N S k h j)
      (origin (stripHeight S k h)) (denominator b) (width b) (height (stripHeight S k h) b) V U A B)
    (boundary : Γ ⊢[PRAAx] boundaryCaps (damped P N S k h p (cutoff S k h j))
      (origin (stripHeight S k h)) (denominator b) (width b) (height (stripHeight S k h) b) one
      (positionalWeight S k h) (natCode (positionalWeight S k h*(M*M)))) :
    Γ ⊢[PRAAx] bounded (evaluate P (GaussianSquareGrid.node (origin (stripHeight S k h)) (denominator b) (width b) i)) (num 4*M)
      (pw two (num 20)*(S*S)) := by
  let Y := stripHeight S k h
  let F := positionalWeight S k h
  let C := damped P N S k h p (cutoff S k h j)
  let nC := dampedDegree N S k h j
  let D := denominator b
  let x := column (width b) i
  let y := row (width b) i
  let imag := imaginaryNumerator Y b y
  let z := GaussianSquareGrid.node (origin Y) D (width b) i
  have hS₀ : Γ ⊢[PRAAx] le one S := le_trans (pw_one_le Common.one_le_two k) hS
  have hFive := le_trans (height_ge_five S k h hS₀) hj
  have bPos : Γ ⊢[PRAAx] le one b := le_trans (Common.one_le_succ _) hb
  have dPos := denominator_positive b bPos
  have hlen : Γ ⊢[PRAAx] length C ≐ succ nC := damped_length _ _ _ _ _ _ _
  have hN := degree_at_least_three N S k h j hFive
  have step := mesh_step F V U A B b hU hB hb
  have max := rectangle_score_le C nC (origin Y) D (width b) (height Y b) one F V U A B
    (natCode (F*(M*M))) i hlen hN hU hB dPos hi step inside boundary
  have dampedBound : Γ ⊢[PRAAx] bounded (evaluate C z) M one :=
    bound_of_score_upper C z one F M (positional_weight_positive S k h) max
  have read := indexed_read Y b i bPos
  have disk := bound_congr read (.eqRefl _) (.eqRefl _) (node_bound Y b i bPos hi)
  have actual := recover_at_target P N S k h p j x D M imag hk hS dPos hx hy hp hFive hP disk
    (bound_congr (evaluate_congr (.eqRefl C) read) (.eqRefl _) (.eqRefl _) dampedBound)
  exact bound_congr (evaluate_congr (.eqRefl P) read.eqSymm) (.eqRefl _) (.eqRefl _) actual

#print axioms recover_from_maximum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMaximum

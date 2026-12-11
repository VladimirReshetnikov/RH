import IPRADerivations.Core.EvalTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootFullTurnComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedAtOneMachinTurn
import IPRADerivations.Analysis.Trigonometry.Arctangent.PartialSums.GaussianArctangentPartialUnitEndpoint
import IPRADerivations.Analysis.Trigonometry.Arctangent.Turns.GaussianArctangentExponentialPeriod
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianCyclicExponentialRoots

/-! The literal Machin additive roots of the character evaluator agree
quantitatively with the analytic Gaussian Fourier client's cyclic
root observations. Both connections are native iPRA derivations. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMachinFourierPhase

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootFullTurnComparison (root_reference_distance)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianArctangentExponentialPeriod (fullTurnF fullTurnData fullTurnRadius original_full_turn_input)
open GaussianArctangentPartialUnitEndpoint (unit_endpoint_cross)
open GaussianArctangentQuarterExponential (quarterF quarter_regular)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialRadiusIndependence (input_widen)
open GaussianNameArithmetic (add_equivalent add_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_to_diagonal cross_trans)
open GaussianRadiusExponentialName (subst_sample)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open RetainedAtOneMachinTurn (at_one_full_turn_cross)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The two full-turn names agree on the native at-one quadrature.
The branch-identification and unit-endpoint theorems provide the two
premises of this comparison. -/
theorem machin_gamma_full_turn_cross (x y : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent CharacterMachinFullTurnName.fullTurnName fullTurnF x (fullTurnData y) := by
  let f := GaussianArctangentPartialQuadrature.nameF
  let z : PTm n := GaussianArctangentPartialQuadrature.data one one
  have hf := GaussianArctangentPartialQuadrature.name_regular (Γ := Γ) (one : PTm n) one (le_refl one) (le_refl one)
  have hg := quarter_regular (Γ := Γ) y
  have point := cross_to_diagonal (Γ := Γ) f quarterF z y (unit_endpoint_cross y)
  have plus := add_equivalent f quarterF f quarterF z y z y hf hg hf hg point point
  have plusF := add_fast f f z z hf hf
  have plusG := add_fast quarterF quarterF y y hg hg
  have doubled := cross_to_diagonal _ _ _ _ plus
  have four : Γ ⊢[PRAAx] crossEquivalent RetainedInteriorSquareObservation.atOneFourF fullTurnF
      (RetainedInteriorSquareObservation.atOneFourData : PTm n) (fullTurnData y) :=
    add_equivalent _ _ _ _ _ _ _ _ plusF plusG plusF plusG doubled doubled
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (at_one_full_turn_cross x)) four

/-- At the paid phase clock the exact root sample used in the
character and Gauss sums approximates the analytic cyclic root. -/
theorem machin_gamma_root_distance (p t m r x y : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r m) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p m r) (GaussianCyclicExponentialRoots.sample t r m y)
      (one+pw (num 3) (num 8)*two) (unit t) := by
  have radius : Γ ⊢[PRAAx] (num 8 : PTm n) ≐ fullTurnRadius := by
    unfold fullTurnRadius GaussianArctangentExponentialPeriod.twiceRadius GaussianArctangentQuarterExponential.radius
    ipra_ring
  have cap : Γ ⊢[PRAAx] le fullTurnRadius (num 8 : PTm n) := le_congr radius (.eqRefl _) (le_refl _)
  have source := input_widen fullTurnF fullTurnRadius (num 8) (fullTurnData y) (original_full_turn_input y) cap
  have machine := root_reference_distance fullTurnF p m r t x (fullTurnData y) hm hr hp source
    (machin_gamma_full_turn_cross x y)
  let angle := GaussianCyclicExponentialRoots.angleData r m y
  have read : Γ ⊢[PRAAx] GaussianRadiusExponentialName.sample GaussianCyclicExponentialRoots.angleF (num 8) t angle ≐
      GaussianCyclicExponentialRoots.sample t r m y := by
    ipra_congr (GaussianRadiusExponentialName.sample GaussianCyclicExponentialRoots.angleF (var 0) (var 1) (var 2) : PTm 3)
      with [radius, .eqRefl t, .eqRefl angle] using [GaussianCyclicExponentialRoots.sample, GaussianCyclicExponentialRoots.rootData,
        GaussianCyclicExponentialRoots.rootF, GaussianRadiusExponentialName.sample]
  exact distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) machine

#print axioms machin_gamma_full_turn_cross
#print axioms machin_gamma_root_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMachinFourierPhase

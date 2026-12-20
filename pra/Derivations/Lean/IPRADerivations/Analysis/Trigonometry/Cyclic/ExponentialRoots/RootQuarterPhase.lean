import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.RootPhaseArithmetic
import IPRADerivations.Analysis.Exponential.Estimates.GaussianExponentialLinearRemainder

/-! For an angular difference of at most a sixth of a turn, the root at a quarter of that angle is within 4/9 of one at every finite clock. -/

set_option autoImplicit false
set_option maxHeartbeats 208000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalQuarter

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qadd qmul_canonical)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono)
open GaussianRationalSyntheticDivision (qone qadd_sub_cancel)
open CharacterRootObservation (rootSample phaseInput)
open CharacterRootPhaseArithmetic (phaseInput_radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem input (p h r : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le (num 6*r) h) :
    Γ ⊢[PRAAx] bounded (phaseInput p (num 4*h) r) one (num 3) := by
  have hE := Common.one_le_mul (num 4) _ (by ipra_le!) hh
  have b := phaseInput_radius p _ r _ _ hE (le_refl _) (CharacterPiRadius.piSample_bounded (p+num 3))
  exact bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ hE (le_refl _)) (by ipra_le!)
    (by ipra_le 4*sl hr) b

theorem chord (p h r : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le (num 6*r) h) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p (num 4*h) r) qone (num 4) (num 9) := by
  let q := phaseInput p (num 4*h) r
  have hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical q := qmul_canonical _ _
  have b := input p h r hh hr
  have t : Γ ⊢[PRAAx] le one (num 3) := by ipra_le!
  have s : Γ ⊢[PRAAx] le one (num 9) := by ipra_le!
  have raw := GaussianExponentialLinearRemainder.original_finite_linear_remainder q one (num 3)
    (num 21+p) t t b hc (by ipra_le!)
  have left := distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (by ipra_ring :
    Γ ⊢[PRAAx] num 3*num 3 ≐ num 9) raw
  have lin : Γ ⊢[PRAAx] distanceBounded (qadd qone q) qone one (num 3) :=
    bound_congr (qadd_sub_cancel qone q hc).eqSymm (.eqRefl _) (.eqRefl _) b
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ s left
      (distance_radius_mono _ _ _ _ (num 3) _ t s (by ipra_le!) lin))

#print axioms input
#print axioms chord

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalQuarter

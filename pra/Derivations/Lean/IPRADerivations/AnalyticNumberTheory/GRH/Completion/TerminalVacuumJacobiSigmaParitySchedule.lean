import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParitySampling

/-! A closed iPRA approximation at arbitrary requested precision with every cutoff and observation index fixed by primitive-recursive terms. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParitySchedule

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiWindow (window)
open TerminalVacuumJacobiSigmaParityRadius (margin)
open TerminalVacuumJacobiSigmaParityBudget (cutoff extent self_bound)
open TerminalVacuumJacobiSigmaParityPrecision (stage)
open TerminalVacuumJacobiSigmaParityObservationError (allowance square_error)
open TerminalVacuumJacobiSigmaParityObservations (observed)
open TerminalVacuumJacobiSigmaParitySampling (floorIndex accuracy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def statement (N d m : PTm n) (a b r s : ZT n) :=
  let T := stage N (succ m) b s
  let j := floorIndex N d T m a b r s
  let p := phasePrecisionFloor j
  let q := T*T+j
  let c := numerator d j
  let e := denominator j
  (le one N ⋏ le (num 5) d) ⟶
    distanceBounded (qmul (window p q N c e (extent T) a b) (window p q N c e (extent T) r s))
      (observed N d (cutoff T) j a b r s) one (unit m)

theorem result (N d m : PTm n) (a b r s : ZT n) :
    Γ ⊢[PRAAx] statement N d m a b r s := by
  let T := stage N (succ m) b s
  let j := floorIndex N d T m a b r s
  have big : Γ ⊢[PRAAx] le (num 20) T :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have fit : Γ ⊢[PRAAx] lt (margin N b s) T := by unfold T stage; ipra_le!
  have paid : Γ ⊢[PRAAx] le (succ m) T := le_add_left _ _
  refine .impI ?_
  have h : (le one N ⋏ le (num 5) d) :: Γ ⊢[PRAAx] le one N ⋏ le (num 5) d := Prf.hyp0
  exact accuracy N d (phasePrecisionFloor j) (T*T+j) j j T m a b r s h.andE₁ h.andE₂
    (le_refl _) (le_add_left _ _) (le_refl _) big.wk (le_add_right _ _) fit.wk paid.wk (le_refl _)

theorem result_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 11
    (statement (var 0) (var 1) (var 2)
      ⟨var 3,var 4⟩ ⟨var 5,var 6⟩ ⟨var 7,var 8⟩ ⟨var 9,var 10⟩) :=
  closeUniv 11 (result _ _ _ _ _ _ _)

#print axioms result
#print axioms result_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParitySchedule

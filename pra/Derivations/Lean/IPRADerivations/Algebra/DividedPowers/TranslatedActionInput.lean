import IPRADerivations.Algebra.DividedPowers.TranslatedOrbit
import IPRADerivations.Algebra.DividedPowers.TranslatedScalarInput
import IPRADerivations.Algebra.FiniteSeries.ProjectedCoordinateLeading
import IPRADerivations.Algebra.FiniteSeries.MonicUnitProjection

/-! # Recover the input test from the original scalar action

Use the same number of residue coordinates before and after reduction.
The coordinate change preserves the first surviving row. Its scalar
value gives the test on the translated parameter at any precision
strictly above the degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Coefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem translated_input_of_action (p k D R S d a b E f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (width : Γ ⊢[PRAAx] le two D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hd : Γ ⊢[PRAAx] le one d) (room : Γ ⊢[PRAAx] lt d k)
    (div : Γ ⊢[PRAAx] dvd p (pw p k))
    (hom : Γ ⊢[PRAAx] coeffHom projectBody (pw p k) D R S p D zero zero (pairT p D))
    (data : let q := pw p k
      Γ ⊢[PRAAx] scalarCurveData p k D D R S d a (coeffScalar q D R S p) b E f) :
    let q := pw p k
    Γ ⊢[PRAAx] lt (succ D) (succ d) ⟶ scalarInputTest p k D (succ D)
      (curveParameter p k D D R S d a) (coeffScale q D b (coeffUnit q D R S)) := by
  intro q
  have hD := le_trans Common.one_le_two width
  have scalar := MonicCoefficients.project_scalar_unit p q D D R S zero b hp.andE₁ hq div hD (le_refl D) hR
  unfold scalarCurveData at data
  ipra_rcases data as ⟨he,change,motion⟩
  refine translated_input_of_row p k D R S d a _ E f hp hq width hR hd room he change motion.andE₁ ?_
  refine projected_coordinate_leading q p D D R S d E f _ hp.andE₁ hq hD hD hR hom hd he (.impI ?_)
  have hi : lt (succ D) (succ d) :: Γ ⊢[PRAAx] lt (succ D) (succ d) := .hyp0
  have row := motion.andE₂.wk.impE hi
  exact .andI row.andE₁ ((project_jet_at _ _ _ _ _ hi).eqSymm.eqTrans (row.andE₂.eqTrans scalar.wk.eqSymm))

#print axioms translated_input_of_action

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared

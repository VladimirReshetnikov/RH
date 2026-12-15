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

theorem translated_input_of_projected_action (p k D I R S U T d a b E f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (width : Γ ⊢[PRAAx] le two I) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hd : Γ ⊢[PRAAx] le one d) (room : Γ ⊢[PRAAx] lt d k)
    (div : Γ ⊢[PRAAx] dvd p (pw p k))
    (hU : Γ ⊢[PRAAx] lt U (pw p D))
    (hom : Γ ⊢[PRAAx] coeffHom projectBody (pw p k) D R S p D U T (pairT p D))
    (he : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) E two)
    (change : let q := pw p k
      Γ ⊢[PRAAx] curveParameter p k D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a)
          (coordinateGenerator q D R S d E))
    (motion : let q := pw p k
      Γ ⊢[PRAAx] projectedCurveAction p k D I D R S U T d a (coeffScalar q D R S p) b f) :
    let q := pw p k
    Γ ⊢[PRAAx] lt (succ I) (succ d) ⟶ scalarInputTest p k D (succ I)
      (curveParameter p k D I R S d a) (coeffScale q D b (coeffUnit q D R S)) := by
  intro q
  have unit := (MonicCoefficients.unit_basis p D zero T hp.andE₁ hD
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) D)).eqTrans
      (MonicCoefficients.unit_basis p D U T hp.andE₁ hD hU).eqSymm
  have scalar := (MonicCoefficients.project_scalar_unit p q D D R S T b hp.andE₁ hq div hD
    (le_refl D) hR).eqTrans (scalar_right_congr _ _ b unit)
  refine translated_input_of_row p k D I R S d a _ E f hp hq hD width hR hd room he change motion.andE₁ ?_
  refine projected_coordinate_leading_at q p D I D R S U T d E f _ hp.andE₁ hq hD hD hR hU hom hd he
    (.impI ?_)
  have hi : lt (succ I) (succ d) :: Γ ⊢[PRAAx] lt (succ I) (succ d) := .hyp0
  have row := motion.andE₂.wk.impE hi
  exact .andI row.andE₁ ((project_jet_at _ _ _ _ _ hi).eqSymm.eqTrans (row.andE₂.eqTrans scalar.wk.eqSymm))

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
      (curveParameter p k D D R S d a) (coeffScale q D b (coeffUnit q D R S)) :=
  translated_input_of_projected_action p k D D R S zero zero d a b E f hp hq width
    (le_trans Common.one_le_two width) hR hd room div (pw_one_le (le_trans Common.one_le_two hp.andE₁) D)
    hom data.andE₁ data.andE₂.andE₁ data.andE₂.andE₂

#print axioms translated_input_of_projected_action
#print axioms translated_input_of_action

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared

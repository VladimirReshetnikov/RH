import IPRADerivations.Algebra.DividedPowers.CurveCoordinate
import IPRADerivations.Algebra.DividedPowers.CurveDivisibility
import IPRADerivations.Algebra.FiniteSeries.ScalarResidueInput

/-! # Recover the translated parameter test from the action

The full residue row determines the input coefficient. The implication
is vacuous if the first nonlinear degree is past the truncation. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory
open GRH.HeckeColengthResidueSums (scalarVector)
open Primes (prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def curveInputTest (p d D I R S a B : PTm n) :=
  let T := curveParameter p (d+d) D I R S d a
  lt (succ I) (succ d) ⟶ scalarInputTest p (d+d) D (succ I) T B
omit [Coefficients] in
ipra_subst curveInputTest [subst_scalarInputTest,subst_curveParameter]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

theorem translated_input_of_row (p k D R S d a B E f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (width : Γ ⊢[PRAAx] le two D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hd : Γ ⊢[PRAAx] le one d) (room : Γ ⊢[PRAAx] lt d k)
    (he : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) E two)
    (change : let q := pw p k
      Γ ⊢[PRAAx] curveParameter p k D D R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a)
          (coordinateGenerator q D R S d E))
    (act : let q := pw p k
      let Y := translatedCoordinate p k D R S d a
      Γ ⊢[PRAAx] jetRescale q D R S (succ d) (coeffScalar q D R S p) Y ≐
        evalJet q D R S d (succ d) Y f)
    (row : let q := pw p k
      Γ ⊢[PRAAx] lt (succ D) (succ d) ⟶
        scalarVector p D one (entry (coordinateAction q D R S d E f) (succ D)) ≐ scalarVector p D one B) :
    Γ ⊢[PRAAx] lt (succ D) (succ d) ⟶
      scalarInputTest p k D (succ D) (curveParameter p k D D R S d a) B := by
  let q := pw p k
  let T := curveParameter p k D D R S d a
  have hD := le_trans Common.one_le_two width
  have init := curve_parameter_initial p k D D R S d a hp hq hD hR hd
  have div := curve_parameter_divisible p k D D R S d a hp hq hD hR
  have supp : Γ ⊢[PRAAx] congruenceSupport q D (succ d) D one T :=
    congruence_part_support _ _ _ _ _ _
  have eq := curve_coordinate_action p k D D R S d a E (coeffScalar q D R S p) f hp hq hD hR hd he change act
  refine .impI ?_
  have hm : lt (succ D) (succ d) :: Γ ⊢[PRAAx] lt (succ D) (succ d) := .hyp0
  exact scalar_input_of_projection p k D R S d D T _ B hp.andE₁.wk hq.wk hD.wk hR.wk hd.wk width.wk
    init.andE₁.wk init.andE₂.wk div.wk supp.wk eq.wk
    (fun A => MonicCoefficients.monic_unit_action q D R S A hq.wk hD.wk hR.wk)
    hm (lt_of_le_of_lt (Common.le_of_lt_succ hm) room.wk) (row.wk.impE hm)

#print axioms translated_input_of_row

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared

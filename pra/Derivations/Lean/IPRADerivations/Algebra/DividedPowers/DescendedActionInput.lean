import IPRADerivations.Algebra.DividedPowers.TranslatedActionInput
import IPRADerivations.Algebra.DividedPowers.DescendedLinearOrbit
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ExponentialScales

/-! # Input coefficient from a descended linear orbit

The symmetry orbit has order p²−1. Both coefficient rings may
have arbitrary dimension, and the full residue projection can
have a nonzero monic relation. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Coefficients
open ExponentialScales (inertDegree inert_degree inert_square)
open DividedPowers.OrdinaryRing

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- Keep the action on the filtered parameter along with the input
test so that subsequent rescaling needs no second descent. -/
def filteredCurveInput (p d D I R S a b E H : PTm n) :=
  let q := pw p (d+d)
  let Y := curveParameter p (d+d) D I R S d a
  curveInputTest p d D I R S a (coeffScalar q D R S b) ⋏
    (jetRescale q D R S (succ d) (coeffScalar q D R S p) Y ≐ evalJet q D R S d (succ d) Y H) ⋏
    jetVanish q D (succ d) E two ⋏ Y ≐ evalJet q D R S d (succ d)
      (translatedCoordinate p (d+d) D R S d a) (coordinateGenerator q D R S d E)
omit [Coefficients] in
ipra_subst filteredCurveInput [subst_curveInputTest,subst_coeffScalar,subst_curveParameter,
  subst_jetRescale,subst_evalJet,subst_jetVanish,subst_translatedCoordinate,subst_coordinateGenerator,pw]

theorem descended_action_input (φ ψ : PTm 2) (p d D R S U T a b J r s x y l m α c W g f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (hU : Γ ⊢[PRAAx] lt U (pw p D))
    (hom : Γ ⊢[PRAAx] coeffHom projectBody (pw p (d+d)) D R S p D U T (pairT p D))
    (hc : Γ ⊢[PRAAx] neg (dvd p c))
    (hl : Γ ⊢[PRAAx] le one l) (hm : Γ ⊢[PRAAx] le one m)
    (data :
      let q := pw p (d+d)
      let Z := linearSpeed q J r s l m α
      let z := coeffLift p (d+d) J r s Z
      let Y := translatedCoordinate p (d+d) J r s d (inst2 φ a x)
      Γ ⊢[PRAAx] splitCoeffMap φ ψ q D R S J r s x y ⋏ coeffLinear φ ψ q D R S J r s x y ⋏
        inverseNormResidue p (d+d) J r s Z c W ⋏ primitiveResidue p (d+d) J r s z (pred (pw p two)) ⋏
        jetRescale q J r s (succ d) α Y ≐ evalJet q J r s d (succ d) Y g ⋏
        projectedCurveAction p (d+d) D (inertDegree p) D R S U T d a (coeffScalar q D R S p) b f) :
    ∃ E H : PTm n, Γ ⊢[PRAAx] filteredCurveInput p d D (inertDegree p) R S a b E H := by
  let E := inertCoordinate φ ψ p (d+d) D (inertDegree p) d a J r s x y l m α g
  refine ⟨E, coordinateAction (pw p (d+d)) D R S d E f, ?_⟩
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  ipra_rcases data as ⟨split,lin,norm,gen,sym,act⟩
  have change := inert_coordinate_change φ ψ p (d+d) D (inertDegree p) R S d a J r s x y l m α c W g
    hp hk hD hR hd (inert_square p hp) hc hl hm
    (.andI split (.andI lin (.andI norm (.andI gen sym))))
  have room : Γ ⊢[PRAAx] lt d (d+d) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add (le_refl d) hd)
  refine .andI ?_ (.andI (curve_coordinate_action _ _ _ _ _ _ _ _ _ _ _ hp hq hD hR hd
    change.andE₁ change.andE₂ act.andE₁) change)
  exact translated_input_of_projected_action p (d+d) D (inertDegree p) R S U T d a b _ f hp hq
    (inert_degree p hp.andE₁) hD hR hd room (ModularArithmetic.base_divides_power _ _ hp.andE₁ hk)
    hU hom change.andE₁ change.andE₂ act

#print axioms subst_filteredCurveInput
#print axioms descended_action_input

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared

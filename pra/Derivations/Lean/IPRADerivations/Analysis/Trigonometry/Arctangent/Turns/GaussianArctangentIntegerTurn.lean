import IPRADerivations.Analysis.Exponential.IntegerPowers.GaussianBoundedIntegerExponential
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics
import IPRADerivations.Analysis.Trigonometry.Arctangent.Turns.GaussianArctangentExponentialPeriod
import IPRADerivations.Analysis.Trigonometry.Arctangent.Turns.GaussianArctangentOriginalExponential

/-! An internal natural multiple of a full arctangent turn has unit
exponential. It can be removed from a bounded named phase. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianArctangentIntegerTurn

open_ipra
open GaussianArctangentExponentialPeriod (fullTurnF fullTurnData fullTurnRadius original_full_turn_input original_full_turn_cross
  enlarge_input same_exp_different_radius)
open GaussianArctangentOriginalExponential (original_finite_estimate)
open GaussianBoundedIntegerExponential (integer_power_cross)
open GaussianBoundedIntegerExponentialStages (input expF expData stageData scaledF radius stage_input)
open GaussianExponentialAddition (exponential_add_cross)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianNameArithmetic (addF addData multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianRadiusExponentialName (nameF data name_regular)
open GaussianRationalReciprocal (qone qone_bounded)
open GaussianRationalRoundedPower (qone_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem full_turn_source (x : PTm n) : Γ ⊢[PRAAx] input fullTurnF fullTurnRadius (fullTurnData x) qone one :=
  .andI (original_full_turn_input x) (.andI (original_full_turn_cross x (num 129) (original_finite_estimate x)) qone_bounded)

/-- The actual capped integer exponential of the original full turn is
unit at every internal natural multiplier, including zero. -/
theorem integer_turn_cross (E x : PTm n) : Γ ⊢[PRAAx]
    crossEquivalent (expF fullTurnF) constantF (expData E E fullTurnRadius (fullTurnData x)) qone := by
  have power := integer_power_cross fullTurnF E fullTurnRadius (fullTurnData x) qone one (full_turn_source (Γ := Γ) x)
  exact cross_trans _ _ _ _ _ _ power (NameTactics.constant_eq_cross (qone_power E))

/-- Adding any internal natural number of full turns preserves the
exponential of an original bounded Gaussian name. -/
theorem integer_turn_translation (f : PR 2) (R x E z : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hf : Γ ⊢[PRAAx] GaussianRadiusExponentialName.input f R x) :
    let g := scaledF fullTurnF
    let y := stageData E E (fullTurnData z)
    let S := R+radius E fullTurnRadius
    Γ ⊢[PRAAx] crossEquivalent (nameF (addF f g)) (nameF f) (data (S+S) (addData x y)) (data R x) := by
  intro g y S
  let J := radius E fullTurnRadius
  let a := data S x
  let b := data S y
  have hS : Γ ⊢[PRAAx] le one S := le_trans hR (le_add_right _ _)
  have turnInput : Γ ⊢[PRAAx] GaussianRadiusExponentialName.input g J y :=
    stage_input fullTurnF E E fullTurnRadius (fullTurnData z) qone one (full_turn_source z) (le_refl _)
  have scaledInput := enlarge_input f R S x hf (le_add_right _ _)
  have turnScaled := enlarge_input g J S y turnInput (le_add_left _ _)
  have frozen : Γ ⊢[PRAAx] crossEquivalent (nameF g) constantF b qone :=
    cross_trans _ _ _ _ _ _ (same_exp_different_radius g S J y turnScaled turnInput) (integer_turn_cross E z)
  have product : Γ ⊢[PRAAx] crossEquivalent (multiplyF (nameF f) (nameF g)) (nameF f)
      (multiplyData (nameF f) (nameF g) a b) a := by
    ipra_name_ring with [frozen, name_regular f S x scaledInput, name_regular g S y turnScaled] using [a, b]
  exact cross_trans _ _ _ _ _ _
    (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (exponential_add_cross f g S x y hS scaledInput turnScaled)) product)
    (same_exp_different_radius f S R x scaledInput hf)

#print axioms integer_turn_cross
#print axioms integer_turn_translation

end LeanProofs.IPRA.Analysis.GaussianArctangentIntegerTurn

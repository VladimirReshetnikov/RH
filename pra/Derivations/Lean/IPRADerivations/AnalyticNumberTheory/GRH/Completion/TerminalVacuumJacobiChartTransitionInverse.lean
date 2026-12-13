import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiChartOverlap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiOriginFloor

/-! The exponential transition between nested Jacobi bands is
apart from zero and has a two-sided inverse as a native name. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiChartTransitionInverse

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianBoundedInverseApartness (weaken_denominator)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast multiply_equivalent)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_to_diagonal cross_trans)
open GaussianNameReciprocal (anchor apart product_one_left)
open GaussianNameRingLaws (oneF one_fast one_name_cross multiply_one_left multiply_associative)
open GaussianRationalLowerBounds (lower_congr name_lower)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiChartOverlap (tF cF tData cData named_chart_overlap)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiGaugeSamples (denominator_positive)
open TerminalVacuumJacobiGaugeTransition (radialGap)
open TerminalVacuumJacobiOriginFloor (decay_floor)
open TerminalVacuumJacobiTransitionName (denominatorBase radialData radialClock radial_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def radialCeiling (d S : PTm n) := (two*d)*S
def radialDivisor (d S : PTm n) := num 8*pw (num 3) (radialCeiling d S)
def radialHeight (d S : PTm n) := binaryLength (radialDivisor d S)

def ceiling (d H J : PTm n) := radialCeiling d (radialGap H J)
def divisor (d H J : PTm n) := radialDivisor d (radialGap H J)
def height (d H J : PTm n) := radialHeight d (radialGap H J)

/-- A native radial exponential is apart from zero at a computed
observation, uniformly for the independent CM and exponential clocks. -/
theorem radial_apart (R S d : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] apart tF (radialHeight d S) (radialData R S d) := by
  let k := radialHeight d S
  let v := radialClock d S (anchor k)
  let e := denominator v
  let c := numerator d v
  let D := e*R
  let T := radialCeiling d S
  let B := radialDivisor d S
  let u := ap2 tF (anchor k) (radialData R S d)
  have coeff := coefficient_range d v hd
  have hD := Common.one_le_mul e R coeff.andE₁ hR
  have time : Γ ⊢[PRAAx] le (c*S) (T*D) := by
    change Γ ⊢[PRAAx] le (c*S) ((two*d*S)*(e*R))
    have scale : Γ ⊢[PRAAx] le c ((two*d)*e) := coeff.andE₂.andE₂
    ipra_le 𝔞 S*sl scale+2*𝔞 d*𝔞 S*𝔞 e*sl hR
  have late : Γ ⊢[PRAAx] le k v := le_trans (le_add_right _ _) (le_add_right _ _)
  have cap : Γ ⊢[PRAAx] le B (unit k) := (binary_length_correct (Γ := Γ) B).andE₁
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ (by ipra_le!)
    (GaussianFactorBudget.power_positive _ _ (by ipra_le!))
  have floor := decay_floor v (c*S) D T hD time (le_trans cap (unit_monotone late))
  have exactRead := radial_at (Γ := Γ) R S d (anchor k)
  have native : Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower u (num 7) B :=
    lower_congr exactRead.eqSymm (.eqRefl _) (.eqRefl _) floor
  exact name_lower u (num 7) (unit k) (by ipra_le!) (le_trans hB cap)
    (weaken_denominator u (num 7) B (unit k) hB cap native)

theorem transition_apart (N d H J : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] apart tF (height d H J) (tData N d H J) := by
  have h := Common.one_le_mul two N Common.one_le_two hN
  exact radial_apart (denominatorBase N) (radialGap H J) d (Common.one_le_mul _ _ h h) hd

def inverseF : PR 2 := GaussianNameReciprocal.nameF tF
def inverseData (N d H J : PTm n) :=
  GaussianNameReciprocal.nameData (height d H J) (tData N d H J)

/-- The named inverse transition recovers the smaller chart from the
larger one, on their entire common band. -/
theorem invert_overlap (N d H J : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hb : Γ ⊢[PRAAx] le (zabs b) H) (h : Γ ⊢[PRAAx] le H J) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF inverseF cF) cF
      (multiplyData inverseF cF (inverseData N d H J) (cData N d J a b)) (cData N d H a b) := by
  let k := height d H J
  let x := tData N d H J
  let y := inverseData N d H J
  let z := cData N d H a b
  let Z := cData N d J a b
  let W := multiplyData tF cF x z
  let V := multiplyData inverseF tF y x
  have xt := TerminalVacuumJacobiTransitionName.point_name N d H J hN hd
  have zt := TerminalVacuumJacobiGaugeValueName.point_name N d H a b hN hd
  have Zt := TerminalVacuumJacobiGaugeValueName.point_name N d J a b hN hd
  have nonzero := transition_apart N d H J hN hd
  have yt := GaussianNameReciprocal.name_fast tF k x xt nonzero
  have seam := named_chart_overlap N d H J a b hN hd hb h
  have enter := multiply_equivalent inverseF inverseF cF (multiplyF tF cF) y y Z W yt yt Zt
    (multiply_fast _ _ _ _ xt zt) (cross_to_diagonal _ _ _ _ (cross_refl _ _ yt))
    (cross_to_diagonal _ _ _ _ (cross_symm _ _ _ _ seam))
  have assoc := cross_symm _ _ _ _ (multiply_associative inverseF tF cF y x z yt xt zt)
  have inverse : Γ ⊢[PRAAx] crossEquivalent (multiplyF inverseF tF) oneF V z :=
    cross_trans _ _ _ _ _ _ (product_one_left tF k x xt nonzero) (one_name_cross x z)
  have cancel := multiply_equivalent (multiplyF inverseF tF) oneF cF cF V z z z
    (multiply_fast _ _ _ _ yt xt) (one_fast z) zt zt
    (cross_to_diagonal _ _ _ _ inverse) (cross_to_diagonal _ _ _ _ (cross_refl _ _ zt))
  exact cross_trans _ _ _ _ _ _ (cross_trans _ _ _ _ _ _ (cross_trans _ _ _ _ _ _ enter assoc) cancel)
    (multiply_one_left cF z zt)

#print axioms radial_apart
#print axioms transition_apart
#print axioms invert_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiChartTransitionInverse

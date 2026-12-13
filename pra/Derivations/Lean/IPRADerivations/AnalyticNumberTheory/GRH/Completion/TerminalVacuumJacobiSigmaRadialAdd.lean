import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodFactor

/-! Add nonnegative rational exponents in the native CM decay.
Both factors and their product may use different observation clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaRadialAdd

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit_positive)
open GaussianEulerDecayGlobalIncrement (product_observation observation_bound)
open GaussianEulerDecayMesh (observation_numerator_congr observation_rescale)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast multiplyModulus product_distance)
open GaussianNameBounds (U sample_bound)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (equivalent_of_envelope multiply_sample_error)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianValueNormalizerExtensionality (rawDiagonal)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiTransitionName (radialData radial_name budget against_radial_name subst_radialData subst_budget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def cost (R A B C d : PTm n) :=
  let x := radialData R A d
  let y := radialData R B d
  (multiplyModulus tF tF x y+one)+(budget d A*U tF y+two*budget d B)+num 10+budget d C

ipra_subst cost

theorem radial_add (R A B C d : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (add : Γ ⊢[PRAAx] A+B ≐ C) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF tF tF) tF
      (multiplyData tF tF (radialData R A d) (radialData R B d)) (radialData R C d) := by
  refine equivalent_of_envelope _ _ _ _ (cost R A B C d) (multiply_fast _ _ _ _
    (radial_name R A d hR hd) (radial_name R B d hR hd)) (radial_name R C d hR hd) ?_
  unfold rawDiagonal
  ipra_enter with [hd,hR,add] using [subst_cost,subst_radialData]
  ipra_scope j sh Δ shifting [R,A,B,C,d]
  let x := radialData R' A' d'
  let y := radialData R' B' d'
  let c := numerator d' j
  let D := denominator j*R'
  have hD := Common.one_le_mul _ _ (coefficient_range d' j hd).andE₁ hR
  have hU := unit_positive (Γ := Δ) j
  have first := multiply_sample_error tF tF x y j (radial_name _ _ _ hR hd) (radial_name _ _ _ hR hd)
  have agree (S : PTm (n+1)) := against_radial_name j j R' S d' j j hR hd (le_refl _) (le_refl _) (le_refl _)
  have cmp := product_distance _ _ _ _ _ _ _ _ _ hU
    (distance_symmetric _ _ _ _ hU (agree A')) (distance_symmetric _ _ _ _ hU (agree B'))
    (sample_bound tF y j (radial_name _ _ _ hR hd)) (observation_bound j (c*A') D hD)
  have eq : Δ ⊢[PRAAx] c*A'*D+c*B'*D ≐ c*C'*D :=
    (by ipra_ring : Δ ⊢[PRAAx] c*A'*D+c*B'*D ≐ c*(A'+B')*D).eqTrans
      (congrMul (congrMul (.eqRefl _) add) (.eqRefl _))
  have read := (observation_numerator_congr _ _ (D*D) j eq).eqTrans (observation_rescale (c*C') D D j hD hD)
  have pair := distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (product_observation j (c*A') D (c*B') D hD hD)
  have start := distance_triangle_same _ _ _ _ _ _ hU first cmp
  have mid := distance_triangle_same _ _ _ _ _ _ hU start (distance_symmetric _ _ _ _ hU pair)
  exact distance_triangle_same _ _ _ _ _ _ hU mid (agree C')

#print axioms radial_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaRadialAdd

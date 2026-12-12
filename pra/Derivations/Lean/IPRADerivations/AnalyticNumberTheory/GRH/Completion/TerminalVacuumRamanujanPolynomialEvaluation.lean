import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicCofactorCap
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScale

/-! The actual signed trace table and the conductor-scaled source
polynomial have cofinally close evaluations at each primitive phase. -/

set_option autoImplicit false
set_option maxHeartbeats 375000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanPolynomialEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalCoefficientScaling (scaled subst_scaled evaluation_linearity)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianRationalHorner (evaluate qmul subst_qmul)
open GaussianRationalMetric (distanceBounded subst_bounded)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalReciprocal (bound_congr)
open GaussianUniformFiniteSumBound (summandsBounded)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalVacuumCyclotomicCofactorCap (coefficientCap)
open TerminalVacuumCyclotomicPowers (generator)
open TerminalVacuumRamanujanPolynomial (polynomial subst_polynomial polynomial_length coefficient_at
  traceData traceBody tracePolynomial synthesis_read observed_at)
open TerminalVacuumRamanujanSynthesis (synthesis value expanded_distance)
open TerminalVacuumRamanujanProjector (error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledPolynomial (f : PTm 2) (P N x : PTm n) := scaled (polynomial f N x) (naturalPoint P)

def sourceCost (f : PTm 2) (N x : PTm n) := coefficientCap (polynomial f N x)

def traceCost (f : PTm 2) (P N x : PTm n) := coefficientCap (tracePolynomial f P N x)

def cost (f : PTm 2) (P N x : PTm n) :=
  succ (pred P)*traceCost f P (succ N) x+succ N*(sourceCost f N x*error P)+P*(succ N*sourceCost f N x)

def observationClock (P N t : PTm n) :=
  TerminalVacuumRamanujanProjector.clock P t+TerminalVacuumCyclotomicPowers.clock (pred P) t+
    TerminalVacuumCyclotomicPowers.clock N t

ipra_subst scaledPolynomial [subst_scaled,subst_polynomial,subst_naturalPoint]

theorem scaled_length (f : PTm 2) (P N x : PTm n) :
    Γ ⊢[PRAAx] length (scaledPolynomial f P N x) ≐ succ N :=
  (GaussianRationalCoefficientScaling.scaled_length _ _).eqTrans (polynomial_length f N x)

theorem polynomial_caps (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] summandsBounded f (succ N) x (sourceCost f N x) one := by
  unfold summandsBounded sourceCost
  ipra_enter [hi] using [TerminalVacuumCyclotomicCofactorCap.subst_coefficientCap,subst_polynomial,subst_bounded,one]
  ipra_scope i sh Δ
  let C := polynomial f (sh N) (sh x)
  have inside : Δ ⊢[PRAAx] lt (monus (sh N) i) (length C) :=
    lt_congr (.eqRefl _) (polynomial_length f (sh N) (sh x)).eqSymm
      (Order.lt_succ_of_le (Common.monus_le_self (sh N) i))
  exact bound_congr (coefficient_at f (sh N) (sh x) i hi) (.eqRefl _) (.eqRefl _)
    (TerminalVacuumCyclotomicCofactorCap.coefficient_bound C (monus (sh N) i) inside)

/-- Compare the actual two stored polynomials before reducing the
trace polynomial modulo the cyclotomic relation. -/
theorem evaluations_at (f : PTm 2) (P N x p A t : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hA : Γ ⊢[PRAAx] lt A P)
    (cop : Γ ⊢[PRAAx] gcd (succ A) P ≐ one)
    (sep : Γ ⊢[PRAAx] le (separationPrecision P) t)
    (late : Γ ⊢[PRAAx] le (observationClock P N t) p) :
    let z := generator p P (succ A)
    Γ ⊢[PRAAx] distanceBounded (evaluate (tracePolynomial f P (succ N) x) z)
      (evaluate (scaledPolynomial f P N x) z) (cost f P N x) (unit t) := by
  intro z
  have traceClock := le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) late
  have projectorClock := le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) late
  have scaledClock := le_trans (le_add_left _ _) late
  have lengthP := (Common.pos_of_one_le hP).eqSymm
  let X := traceData P (succ N) x
  have first := observed_at (traceBody f) (pred P) X p P A (traceCost f P (succ N) x) t hP traceClock
    (polynomial_caps (traceBody f) (pred P) X)
  have traceEq : Γ ⊢[PRAAx] value (traceBody f) p P A (succ (pred P)) X ≐ synthesis f p P A (succ N) x := by
    have changeWidth : Γ ⊢[PRAAx] value (traceBody f) p P A (succ (pred P)) X ≐ value (traceBody f) p P A P X :=
      sum_index_congr _ lengthP (.eqRefl _)
    exact changeWidth.eqTrans (synthesis_read f p P A (succ N) x)
  have mid := expanded_distance f p P A (succ N) x (sourceCost f N x) t hP hA cop sep projectorClock
    (polynomial_caps f N x)
  have last := observed_at f N x p P A (sourceCost f N x) t hP scaledClock (polynomial_caps f N x)
  have hD := unit_positive (Γ := Γ) t
  have first' := distance_congr (.eqRefl _) traceEq (.eqRefl _) (.eqRefl _) first
  have last' := distance_congr (.eqRefl _) (evaluation_linearity (polynomial f N x) (naturalPoint P) z).eqSymm
    (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hD (natural_point_bound P) (distance_symmetric _ _ _ _ hD last))
  exact distance_triangle_same _ _ _ _ _ _ hD (distance_triangle_same _ _ _ _ _ _ hD first' mid) last'

#print axioms evaluations_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanPolynomialEvaluation

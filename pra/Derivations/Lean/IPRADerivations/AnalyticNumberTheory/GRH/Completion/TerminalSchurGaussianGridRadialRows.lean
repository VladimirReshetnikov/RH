import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianSignedNodes

/-! Read the original Gaussian weight at a signed grid address as the
common panel width times one original decay observation. The exponent
uses the very same numerator as the decoded complex node. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianGridRadialRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open GaussianCompactRiemannName (sampleBody sampleData sample_body_at grid)
open GaussianEulerIntegrandName (decayF decayData decayPoint)
open GaussianEvenMomentIntegrand (clock)
open GaussianEvenMomentSymmetricGrid (momentData evaluatorF evaluator_at literal)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNameBounds (U)
open GaussianRationalFiniteSum (multiply_body_at)
open GaussianRationalHorner (qmul canonical)
open GaussianRationalReciprocal (qone power_zero)
open GaussianRationalRiemannRefinement (weight)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalSchurGaussianSignedGrid (panel signedBody positiveBody signed_at)
open TerminalSchurGaussianSignedNodes (step word left span numerator denominator)
open TerminalSchurGaussianTensorGrid (axisData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def decaySample (p A B c d : PTm n) :=
  ap2 decayF (clock p zero A B c d) (decayData (c*(A*A)) (d*(B*B)))

ipra_subst decaySample [GaussianEvenMomentIntegrand.subst_clock,GaussianEulerIntegrandName.decayData,
  GaussianGammaFiniteApproximantName.exponentialInputData,GaussianNameBounds.subst_U]

private theorem literal_zero (p A B c d : PTm n) :
    Γ ⊢[PRAAx] literal false p zero A B c d ≐ decaySample p A B c d := by
  let V := decaySample p A B c d
  have norm0 : Γ ⊢[PRAAx] two*zero ≐ zero := mul_zero two
  let y := GaussianPositiveRationalLogarithm.fraction A B
  have oneTerm : Γ ⊢[PRAAx] GaussianRationalReciprocal.power y (two*zero) ≐ qone :=
    (congrAp2 GaussianRationalReciprocal.powerF norm0 (.eqRefl y)).eqTrans (power_zero y)
  have canon : Γ ⊢[PRAAx] canonical V :=
    GaussianRadiusExponentialName.sample_canonical constantF (U constantF (decayPoint (c*(A*A)) (d*(B*B))))
      (clock p zero A B c d) (decayPoint (c*(A*A)) (d*(B*B)))
  exact (qmul_congr oneTerm (.eqRefl V)).eqTrans (GaussianPolynomialDeterminantTerms.one_mul_canonical V canon)

/-- Exact row readback at either sign without changing the native clock. -/
theorem axis_at (p M a C E c d i : PTm n) :
    let A := a*M+C*panel M i
    let B := E*M
    Γ ⊢[PRAAx] inst2 signedBody i (TerminalSchurGaussianSignedGrid.data M (axisData p M a C E c d)) ≐
      qmul (weight C E M) (decaySample p A B c d) := by
  intro A B
  let r := panel M i
  let W := weight C E M
  let x := momentData zero c d
  let y := sampleData p M a C E x
  let t := grid r M a C E
  have axis := signed_at (Γ := Γ) M i (axisData p M a C E c d)
  have scale : Γ ⊢[PRAAx] inst2 positiveBody r (axisData p M a C E c d) ≐
      qmul W (inst2 (sampleBody (evaluatorF false)) r y) := multiply_body_at _ _ _ _
  have value := sample_body_at (Γ := Γ) (evaluatorF false) r p M a C E x
  have lit := evaluator_at (Γ := Γ) false p t zero c d
  have atGrid : Γ ⊢[PRAAx] decaySample p (fstT t) (sndT t) c d ≐ decaySample p A B c d := by
    have ha : Γ ⊢[PRAAx] fstT t ≐ A := fst_pair A B
    have hb : Γ ⊢[PRAAx] sndT t ≐ B := snd_pair A B
    ipra_congr (decaySample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
      [.eqRefl p,ha,hb,.eqRefl c,.eqRefl d]
  exact axis.eqTrans (scale.eqTrans (qmul_congr (.eqRefl W)
    (value.eqTrans (lit.eqTrans ((literal_zero p (fstT t) (sndT t) c d).eqTrans atGrid)))))

/-- The word-coordinate geometry and the sampled density use the exact
same signed panel and rational denominator. -/
theorem word_axis_at (p M a C E c d w j : PTm n) :
    let z := TerminalSchurGaussianSignedNodes.data M w a C
    let i := digit (two*M) w j
    Γ ⊢[PRAAx] inst2 signedBody i (TerminalSchurGaussianSignedGrid.data M (axisData p M a C E c d)) ≐
      qmul (weight C E M) (decaySample p (numerator j z) (denominator E z) c d) := by
  intro z i
  have s : Γ ⊢[PRAAx] step z ≐ M := fst_pair _ _
  have wy : Γ ⊢[PRAAx] word z ≐ w := (snd_pair _ _).fstE
  have ly : Γ ⊢[PRAAx] left z ≐ a := (snd_pair _ _).sndE.fstE
  have sy : Γ ⊢[PRAAx] span z ≐ C := (snd_pair _ _).sndE.sndE
  have idx : Γ ⊢[PRAAx] TerminalSchurGaussianSignedNodes.addressAt j z ≐ i :=
    GaussianRationalTupleExpansion.digit_congr (congrMul (.eqRefl two) s) wy (.eqRefl j)
  have R : Γ ⊢[PRAAx] panel (step z) (TerminalSchurGaussianSignedNodes.addressAt j z) ≐ panel M i :=
    congrAp2 remF idx s
  have num : Γ ⊢[PRAAx] numerator j z ≐ a*M+C*panel M i :=
    congrAdd (congrMul ly s) (congrMul sy R)
  have den : Γ ⊢[PRAAx] denominator E z ≐ E*M := congrMul (.eqRefl E) s
  refine (axis_at p M a C E c d i).eqTrans (qmul_congr (.eqRefl _) ?_)
  ipra_congr (decaySample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
    [.eqRefl p,num.eqSymm,den.eqSymm,.eqRefl c,.eqRefl d]

/-- Every original row has at least the precision of the axis query. -/
theorem clock_floor (p A B c d : PTm n) : Γ ⊢[PRAAx] le p (clock p zero A B c d) := le_add_right _ _

#print axioms word_axis_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianGridRadialRows

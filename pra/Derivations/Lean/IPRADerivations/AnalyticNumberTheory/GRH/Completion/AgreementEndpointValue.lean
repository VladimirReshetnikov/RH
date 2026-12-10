import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementEndpointCentre
import IPRADerivations.Analysis.Gamma.EulerProducts.CanonicalProducts.Tails.GaussianGammaCanonicalTailExponential

/-!
# The value of the window polynomial at the centre of its chart

Notation of `AgreementEndpointCentre`: `W = buffer f a d N y` is the Taylor polynomial of degree `d`
of the quadrature with the weights `f_i(y)` and the arguments `a_i(y)`, `i < N`;
`centrePoint = qmul (radiusPoint 1 8) qzero` is the code of `ζ = 0` used by the agreement on the
inner disk. In the node-first form `W(ζ) = Σ_{i<N} f_i(y)·E_{d+1}(ζ·a_i(y))`, and `E_{d+1}(0) = 1`
(`GaussianGammaCanonicalTailExponential.scalar_zero_point`), so

  `W(0) = Σ_{i<N} f_i(y)`:

the value at the centre is the plain sum of the weights; it does not read the arguments or the
degree.

* `node_at_centre`: the contribution of the node `i` at `ζ = 0` is `1·f_i(y)`;
* `window_centre_value`: `evaluate (buffer f a d N y) centrePoint ≐ sum f N y`, with no hypothesis;
* `last_window_centre_value`: for the window of the last stage of the normalised node-source
  quadrature, `W_T(0) ≐ Σ_{i<N_T} w̃_i(T', x)`, the sum of the weights
  `nodeJoinWeight (nodeNorm g s₀) g s₀ c T P` over the window of the stage `T' = T(x)`.

With `AgreementEndpointNode.node_join_final_positive11` (every `w̃_i(T',x)` is a nonnegative real)
this is the explicit positive sum behind `AgreementEndpointCentre.agreement_at_centre`.

Not proved here: nothing is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementEndpointValue

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalExponentialTail (scalarPrefix)
open GaussianRationalFiniteSum (termsEqual multiplyBody multiply_body_at)
open GaussianRationalHorner (evaluate qmul qzero subst_qmul subst_qzero)
open GaussianRationalPolynomialExponential (scalarBody)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr qmul_zero_left qmul_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianGammaCanonicalTailExponential (scalar_zero_point)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowProgram)
open ChartRecentringGuard (constantCap)
open FinitePolePilotTail (nodeBody nodeData subst_nodeData node_at buffer_as_nodes)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open AgreementEndpointCentre (centrePoint lastWindow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The contribution of the node `i` at the centre: `E_{d+1}(0·a_i) = 1`. -/
theorem node_at_centre (weight argument : PTm 2) (i d y : PTm n) :
    Γ ⊢[PRAAx] inst2 (nodeBody weight argument) i (nodeData (succ d) centrePoint y) ≐
      inst2 (multiplyBody weight) i (pairT qone y) := by
  have z0 : Γ ⊢[PRAAx] qmul (centrePoint : PTm n) (inst2 argument i y) ≐ qzero :=
    (qmul_congr (qmul_zero_right (radiusPoint one (num 8))) (.eqRefl _)).eqTrans (qmul_zero_left _)
  have e : Γ ⊢[PRAAx] scalarPrefix (qmul centrePoint (inst2 argument i y)) (succ d) ≐ qone :=
    (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl (succ d)) z0).eqTrans (scalar_zero_point d)
  exact (node_at weight argument i (succ d) centrePoint y).eqTrans
    ((qmul_congr (.eqRefl _) e).eqTrans
      ((qmul_commutative _ _).eqTrans (multiply_body_at weight qone i y).eqSymm))

/-- **The value of the window polynomial at the centre is the sum of the weights.** -/
theorem window_centre_value (weight argument : PTm 2) (d N y : PTm n) :
    Γ ⊢[PRAAx] evaluate (buffer weight argument d N y) centrePoint ≐
      GaussianRationalFiniteSum.sum weight N y := by
  have terms : Γ ⊢[PRAAx] termsEqual (nodeBody weight argument) (multiplyBody weight) N
      (nodeData (succ d) centrePoint y) (pairT qone y) := by
    unfold termsEqual
    ipra_enter [] using [subst_nodeData, subst_pairT, subst_qmul, subst_radiusPoint, subst_qzero, subst_qone,
      PTm.subst_num, PTm.subst_succ]
    exact .impI (node_at_centre weight argument (var 0) _ _)
  exact (buffer_as_nodes weight argument d N y centrePoint).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ N _ _ terms).eqTrans
      ((GaussianRationalFiniteSum.sum_multiply weight qone N y).eqTrans
        ((qmul_commutative _ _).eqTrans (qmul_one_right _ (GaussianRationalFiniteSum.sum_canonical _ _ _)))))

/-- **The window of the last stage at the centre**: the sum of the normalised node-source weights
over the window of the stage `T(x)`, at the datum `(T(x), x)`. -/
theorem last_window_centre_value (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] evaluate (lastWindow g s₀ c T P x) centrePoint ≐
      GaussianRationalFiniteSum.sum (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
        (pairT (scalarAt T x) x) :=
  window_centre_value _ _ _ _ _

#print axioms window_centre_value
#print axioms last_window_centre_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementEndpointValue

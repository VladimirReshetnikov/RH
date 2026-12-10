import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalTurnArguments
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalDominationCentre

/-!
# The stage-zero chart of the vertical window is the real window read in the direction `v`

Notation of `VerticalWindowFamily` and `VerticalTurnArguments`: `buffer W a d N x` is the
coefficient list of `ζ ↦ Σ_{i<N} W_i(x)·E_{d+1}(ζ·a_i(x))` (`FinitePolePilotTail.buffer_as_nodes`,
`node_at`), `evaluate` the polynomial evaluator, `turnedTerms a b N x v`: `a_i(x) ≐ v·b_i(x)` for
`i < N`. The window along a path is `vertWindow W a Nw Kp`; its chart at the stage `t` is
`buffer (verticalWeight W a Kp) (lift a) (Kp x) (Nw x) (t, x)` with the weights `W_i·λ_i^t`.

All statements are object-level equations between values of polynomials; no equation between the
coefficient lists themselves is claimed.

## Results

* `turned_evaluation`: **`evaluate (buffer W a d N x) ζ ≐ evaluate (buffer W b d N x) (ζ·v)`**
  under `turnedTerms a b N x v` (`ζ·v = qmul ζ v`; the node `i` is
  `W_i·E_{d+1}(ζ·(v·b_i)) = W_i·E_{d+1}((ζ·v)·b_i)`, by associativity). `W`, `a`, `b` arbitrary
  programs, `v`, `ζ` arbitrary Gaussian rationals; same weights, degree, node count and datum on
  both sides;
* `turned_program_evaluation`: the same for the program `turnedArgument u b`, `v = u(x)`, with no
  hypothesis;
* `stage_zero_chart`: `evaluate (buffer (verticalWeight W a Kp) (lift a) d N (0, x)) ζ ≐
  evaluate (buffer W a d N x) ζ`, for every `a`: the weights of the stage `0` are `W_i·λ_i^0`;
* `stage_zero_turned`, `vert_window_stage_zero`: **the stage-zero chart of the vertical window at
  `ζ` is the chart `buffer W b (Kp x) (Nw x) x` of the quadrature `(W, b)` at `ζ·v`**;
* `stage_zero_real_centre`, `vert_window_centre`: the value of the stage-zero chart at
  `centrePoint` is the value of `buffer W b d' N x` at `centrePoint`, for every degree `d'` (both
  are `Σ_{i<N} W_i(x)`; this needs no relation between `a` and `b`);
* `stage_zero_bound`: a bound `|evaluate (buffer W b d' (Nw x) x) centrePoint| ≤ Bn/Bd` of the
  quadrature `(W, b)` at its centre is the hypothesis `h0` of
  `VerticalDominationCentre.vert_window_domination`;
* `turned_window_domination`, `turned_window_domination_three`: the domination at the centre for a
  vertical direction with all hypotheses on the real quadrature and the direction:
  `|vertWindow(t) at centrePoint| ≤ Bn·(2^p+1)^t/(Bd·(2^p)^t)` (resp. `≤ 3·Bn/Bd` for `t ≤ 2^p`)
  from the bound `Bn/Bd` of `(W, b)` at its centre, `positiveTerms W`, `axisTerms b`,
  `imaginary v`, `|v| ≤ U`, `|b_i| ≤ Rb`, `turnedTerms a b`, `Kp(x) ≐ anchorDegree (U·Rb) p`.

Not proved here (named hypotheses): `turnedTerms a b N x v` for an argument program that is not
`turnedArgument u b`; in the domination statements `positiveTerms W`, `axisTerms b`, `imaginary v`,
the two bounds, `1 ≤ U·Rb`, `1 ≤ Bd`, the degree equation and the bound at the centre of the real
quadrature. The weights `W` are the weights of the quadrature at the first centre of the vertical
path; that they are the weights of a given stage of a real path (a mesh point of the real segment)
is a matter of the choice of the program `W` and is not treated here. The real quadrature is
`buffer W b d' N x` at the datum `x` itself, with the same weight program.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalTurnChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianExponentialImaginaryAxis (imaginary absorb_one)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalFiniteSum (sum sum_index_congr termsEqual)
open GaussianRationalHorner (evaluate qmul subst_qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalPolynomialExponential (scalarBody)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianUniformFiniteSumBound (summandsBounded)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open FinitePolePilotTail (nodeBody nodeData subst_nodeData node_at buffer_as_nodes)
open AnchorGermOverlap (anchorDegree)
open WideTransformCharts (lift lift_eq)
open AgreementEndpointCentre (centrePoint)
open AgreementEndpointValue (window_centre_value)
open VerticalWindowFamily (verticalWeight vertical_weight_at vertWindow vert_window_at)
open VerticalDominationCentre (stage_zero_centre vert_window_domination
  vert_window_domination_three)
open VerticalTurnArguments (turnedArgument turnedTerms subst_turnedTerms turned_term_at
  turned_argument_terms axisTerms turned_imaginary turned_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The chart in the direction `v` -/

/-- One node: `W_i·E_J(ζ·a_i) ≐ W_i·E_J((ζ·v)·b_i)` if `a_i ≐ v·b_i`. -/
theorem turned_node (W a b : PTm 2) (i J ζ x v : PTm n)
    (h : Γ ⊢[PRAAx] inst2 a i x ≐ qmul v (inst2 b i x)) :
    Γ ⊢[PRAAx] inst2 (nodeBody W a) i (nodeData J ζ x) ≐
      inst2 (nodeBody W b) i (nodeData J (qmul ζ v) x) :=
  (node_at W a i J ζ x).eqTrans
    ((qmul_congr (.eqRefl _) (sum_index_congr scalarBody (.eqRefl J)
      ((qmul_congr (.eqRefl ζ) h).eqTrans (qmul_associative ζ v (inst2 b i x)).eqSymm))).eqTrans
      (node_at W b i J (qmul ζ v) x).eqSymm)

/-- **The chart with the arguments `v·b_i` at `ζ` is the chart with the arguments `b_i` at
`ζ·v`.** -/
theorem turned_evaluation (W a b : PTm 2) (d N x v ζ : PTm n)
    (h : Γ ⊢[PRAAx] turnedTerms a b N x v) :
    Γ ⊢[PRAAx] evaluate (buffer W a d N x) ζ ≐ evaluate (buffer W b d N x) (qmul ζ v) := by
  have terms : Γ ⊢[PRAAx] termsEqual (nodeBody W a) (nodeBody W b) N
      (nodeData (succ d) ζ x) (nodeData (succ d) (qmul ζ v) x) := by
    unfold termsEqual
    ipra_enter [hi] with [h] using [subst_turnedTerms, subst_nodeData, subst_qmul,
      PTm.subst_succ]
    exact turned_node W a b (var 0) _ _ _ _ (turned_term_at a b _ _ _ (var 0) h hi)
  exact (buffer_as_nodes W a d N x ζ).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ N _ _ terms).eqTrans (buffer_as_nodes W b d N x (qmul ζ v)).eqSymm)

/-- The same for the program `turnedArgument u b`: no hypothesis. -/
theorem turned_program_evaluation (W b : PTm 2) (u : PTm 1) (d N x ζ : PTm n) :
    Γ ⊢[PRAAx] evaluate (buffer W (turnedArgument u b) d N x) ζ ≐
      evaluate (buffer W b d N x) (qmul ζ (inst1 u x)) :=
  turned_evaluation W (turnedArgument u b) b d N x (inst1 u x) ζ (turned_argument_terms u b N x)

/-! ### The chart of the stage zero -/

/-- One node of the chart of the stage `0`: the weight is `W_i·λ_i^0`. -/
theorem stage_zero_node (W a : PTm 2) (Kp : PTm 1) (i J ζ x : PTm n) :
    Γ ⊢[PRAAx] inst2 (nodeBody (verticalWeight W a Kp) (lift a)) i (nodeData J ζ (pairT zero x)) ≐
      inst2 (nodeBody W a) i (nodeData J ζ x) :=
  (node_at (verticalWeight W a Kp) (lift a) i J ζ (pairT zero x)).eqTrans
    ((qmul_congr
      ((vertical_weight_at W a Kp i zero x).eqTrans
        (qmul_congr (.eqRefl _) (GaussianRationalReciprocal.power_zero _)))
      (sum_index_congr scalarBody (.eqRefl J) (qmul_congr (.eqRefl ζ) (lift_eq a i zero x)))).eqTrans
      ((qmul_associative _ _ _).eqTrans
        ((absorb_one _ _).eqTrans (node_at W a i J ζ x).eqSymm)))

/-- **The chart of the stage `0` of the window along a path is the chart of the quadrature
`(W, a)`**, as values at every `ζ`. -/
theorem stage_zero_chart (W a : PTm 2) (Kp : PTm 1) (d N x ζ : PTm n) :
    Γ ⊢[PRAAx] evaluate (buffer (verticalWeight W a Kp) (lift a) d N (pairT zero x)) ζ ≐
      evaluate (buffer W a d N x) ζ := by
  have terms : Γ ⊢[PRAAx] termsEqual (nodeBody (verticalWeight W a Kp) (lift a)) (nodeBody W a) N
      (nodeData (succ d) ζ (pairT zero x)) (nodeData (succ d) ζ x) := by
    unfold termsEqual
    ipra_enter [_hi] using [subst_nodeData, subst_pairT, PTm.subst_succ]
    exact stage_zero_node W a Kp (var 0) _ _ _
  exact (buffer_as_nodes _ _ d N _ ζ).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ N _ _ terms).eqTrans (buffer_as_nodes W a d N x ζ).eqSymm)

/-- **The chart of the stage `0` at `ζ` is the chart of the quadrature `(W, b)` at `ζ·v`.** -/
theorem stage_zero_turned (W a b : PTm 2) (Kp : PTm 1) (d N x v ζ : PTm n)
    (h : Γ ⊢[PRAAx] turnedTerms a b N x v) :
    Γ ⊢[PRAAx] evaluate (buffer (verticalWeight W a Kp) (lift a) d N (pairT zero x)) ζ ≐
      evaluate (buffer W b d N x) (qmul ζ v) :=
  (stage_zero_chart W a Kp d N x ζ).eqTrans (turned_evaluation W a b d N x v ζ h)

/-- **The stage-zero chart of the vertical window at `ζ` is the chart of the quadrature `(W, b)`
at `ζ·v`** (the demand `q` is arbitrary). -/
theorem vert_window_stage_zero (W a b : PTm 2) (Nw Kp : PTm 1) (q x v ζ : PTm n)
    (h : Γ ⊢[PRAAx] turnedTerms a b (inst1 Nw x) x v) :
    Γ ⊢[PRAAx] evaluate (inst3 (vertWindow W a Nw Kp) zero q x) ζ ≐
      evaluate (buffer W b (inst1 Kp x) (inst1 Nw x) x) (qmul ζ v) := by
  rw [vert_window_at]
  exact stage_zero_turned W a b Kp _ _ x v ζ h

/-! ### The centre -/

/-- The value of the chart of the stage `0` at the centre is the value of the quadrature `(W, b)`
at its centre, for every degree `d'` and every argument program `b`. -/
theorem stage_zero_real_centre (W a b : PTm 2) (Kp : PTm 1) (d d' N x : PTm n) :
    Γ ⊢[PRAAx] evaluate (buffer (verticalWeight W a Kp) (lift a) d N (pairT zero x)) centrePoint ≐
      evaluate (buffer W b d' N x) centrePoint :=
  (stage_zero_centre W a Kp d N x).eqTrans (window_centre_value W b d' N x).eqSymm

/-- The same for the window family. -/
theorem vert_window_centre (W a b : PTm 2) (Nw Kp : PTm 1) (q d' x : PTm n) :
    Γ ⊢[PRAAx] evaluate (inst3 (vertWindow W a Nw Kp) zero q x) centrePoint ≐
      evaluate (buffer W b d' (inst1 Nw x) x) centrePoint := by
  rw [vert_window_at]
  exact stage_zero_real_centre W a b Kp _ d' _ x

/-- **A bound of the quadrature `(W, b)` at its centre is the stage-zero bound `h0` of the
domination.** -/
theorem stage_zero_bound (W a b : PTm 2) (Nw Kp : PTm 1) (q d' x Bn Bd : PTm n)
    (real : Γ ⊢[PRAAx] bounded (evaluate (buffer W b d' (inst1 Nw x) x) centrePoint) Bn Bd) :
    Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow W a Nw Kp) zero q x) centrePoint) Bn Bd :=
  bound_congr (vert_window_centre W a b Nw Kp q d' x).eqSymm (.eqRefl _) (.eqRefl _) real

/-! ### The domination for a vertical direction -/

/-- **Domination at the centre along a vertical direction**: from the bound `Bn/Bd` of the real
quadrature `(W, b)` at its centre, the window along the direction `v` at the stage `t` is at most
`Bn·(2^p+1)^t/(Bd·(2^p)^t)` at the centre. -/
theorem turned_window_domination (W a b : PTm 2) (Nw Kp : PTm 1)
    (t q d' x v U Rb p Bn Bd : PTm n)
    (hR : Γ ⊢[PRAAx] le one (U*Rb)) (hBd : Γ ⊢[PRAAx] le one Bd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree (U*Rb) p)
    (turned : Γ ⊢[PRAAx] turnedTerms a b (inst1 Nw x) x v)
    (hv : Γ ⊢[PRAAx] imaginary v) (hU : Γ ⊢[PRAAx] bounded v U one)
    (posW : Γ ⊢[PRAAx] positiveTerms W (inst1 Nw x) x)
    (axisB : Γ ⊢[PRAAx] axisTerms b (inst1 Nw x) x)
    (rowsB : Γ ⊢[PRAAx] summandsBounded b (inst1 Nw x) x Rb one)
    (real : Γ ⊢[PRAAx] bounded (evaluate (buffer W b d' (inst1 Nw x) x) centrePoint) Bn Bd) :
    Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow W a Nw Kp) t q x) centrePoint)
      (Bn*pw (pw two p+one) t) (Bd*pw (pw two p) t) :=
  vert_window_domination W a Nw Kp t q zero x (U*Rb) p Bn Bd hR hBd hK posW
    (turned_bounded a b _ x v U Rb turned hU rowsB)
    (turned_imaginary a b _ x v turned hv axisB)
    (stage_zero_bound W a b Nw Kp zero d' x Bn Bd real)

/-- The same on a path of at most `2^p` steps: the value at the centre is at most `3·Bn/Bd`. -/
theorem turned_window_domination_three (W a b : PTm 2) (Nw Kp : PTm 1)
    (t q d' x v U Rb p Bn Bd : PTm n)
    (hR : Γ ⊢[PRAAx] le one (U*Rb)) (hBd : Γ ⊢[PRAAx] le one Bd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree (U*Rb) p) (ht : Γ ⊢[PRAAx] le t (pw two p))
    (turned : Γ ⊢[PRAAx] turnedTerms a b (inst1 Nw x) x v)
    (hv : Γ ⊢[PRAAx] imaginary v) (hU : Γ ⊢[PRAAx] bounded v U one)
    (posW : Γ ⊢[PRAAx] positiveTerms W (inst1 Nw x) x)
    (axisB : Γ ⊢[PRAAx] axisTerms b (inst1 Nw x) x)
    (rowsB : Γ ⊢[PRAAx] summandsBounded b (inst1 Nw x) x Rb one)
    (real : Γ ⊢[PRAAx] bounded (evaluate (buffer W b d' (inst1 Nw x) x) centrePoint) Bn Bd) :
    Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow W a Nw Kp) t q x) centrePoint)
      (Bn*num 3) Bd :=
  vert_window_domination_three W a Nw Kp t q zero x (U*Rb) p Bn Bd hR hBd hK ht posW
    (turned_bounded a b _ x v U Rb turned hU rowsB)
    (turned_imaginary a b _ x v turned hv axisB)
    (stage_zero_bound W a b Nw Kp zero d' x Bn Bd real)

#print axioms turned_evaluation
#print axioms turned_program_evaluation
#print axioms stage_zero_chart
#print axioms stage_zero_turned
#print axioms vert_window_stage_zero
#print axioms stage_zero_real_centre
#print axioms vert_window_centre
#print axioms stage_zero_bound
#print axioms turned_window_domination
#print axioms turned_window_domination_three

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalTurnChart

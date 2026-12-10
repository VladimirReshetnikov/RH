import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalMassFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalDominationCentre

/-!
# The mass of the weights along a vertical path from the value of the window at its first centre

Notation of `VerticalWindowFamily` and `VerticalMassFamily`: `w_i(t,x) = W_i(x)·λ_i(x)^t`,
`λ_i(x) = E_{K+1}(a_i(x)/2)`, `K = Kp(x) ≐ anchorDegree R q`. If the starting weights `W_i(x)` are
nonnegative reals (`positiveTerms W N x`) and the arguments are purely imaginary
(`VerticalDominationRows.imaginaryTerms a N x`) with `|a_i(x)| ≤ R`, then `|λ_i^t| ≤ 3` for
`t ≤ 2^q` (`VerticalDominationPower.step_power_three`), so

  `|w_i(t,x)| ≤ 3·W_i(x)`,   and   `Σ_{i<N} 3·W_i(x) = 3·Σ_{i<N} W_i(x) = 3·V_0`,

where `V_0 = Σ_{i<N} W_i(x)` is the value of the chart of the stage `0` at its centre
(`VerticalDominationCentre.stage_zero_centre`): the mass at every stage of a path of at most `2^q`
steps is at most three times the value of the window at the first centre. The majorant is
`3·W_i(x)`, the program `multiplyBody W` at the datum `(3, x)`; it does not depend on the stage.

## Results

* `stage_mass_node`, `stage_mass_rows`: `boundBy (w_i(t,x)) (3·W_i(x))` for `i < N`, `t ≤ 2^p`;
* `stage_mass`: **`massBounded (verticalWeight W a Kp) (multiplyBody W) N (t,x) (3,x) Mn Md`** for
  every stage `t ≤ 2^p`, from `|Σ_{i<N} W_i(x)| ≤ Bn/Bd` and `3·Bn·Md ≤ Mn·Bd`;
* `mass_of_centre_bound`: **item (i′) at every stage from one bound at the first centre.** From
  `|vertWindow(0, q₀, x)(centre)| ≤ Bn/Bd`, `positiveTerms W`, `imaginaryTerms a`, `|a_i(x)| ≤ R`,
  `Kp(x) ≐ anchorDegree R q`, `T ≤ 2^q`, `3·Bn·Md ≤ Mn·Bd` and the payments
  `massPayments Aw D R q Mn Md T P x` (items (ii′), (iii′) at every stage `t < T`):
  `massInputs W a (multiplyBody W) Nw Kp Aw D R q Mn Md (3,x) T P x`;
* `mass_side_of_centre_bound`: the same hypotheses give
  `AgreementChain.sideInputs (vertWindow W a Nw Kp) (onDatum Kp) Aw D T P x`;
* `mass_side_of_centre_three`: the instance `Mn/Md = 3·Bn/Bd`: the payments are
  `3·Bn·3^R ≤ Aw(t,p,x)·Bd` and `3·Bn·2^(k+2) ≤ Bd·2^q` at every stage `t < T`.

Not proved here (named hypotheses): `positiveTerms W`, `imaginaryTerms a`, `|a_i(x)| ≤ R`,
`1 ≤ R`, `1 ≤ Bd`, `1 ≤ Md`, the degree equation, `T ≤ 2^q`, the bound `Bn/Bd` of the value at the
first centre, and the payments at every stage. The same `q` is the precision of the addition law
(the degree) and the logarithm of the admissible number of steps: `T ≤ 2^q` is a condition on the
length of the path. The payments are not reduced to the first stage: that the demands
`horizon D T P (t+1) x` are largest at `t = 0` depends on the schedule `D` and is not derived here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalMassCentre

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianExponentialImaginaryAxis (imaginary)
open GaussianPositiveRadiusFiniteSum (boundBy rowBounds)
open GaussianPositiveRealArithmetic (positive positiveTerms subst_positiveTerms positive_term)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open AnchorGermOverlap (anchorDegree subst_anchorDegree)
open WideTransformCharts (onDatum)
open AgreementEndpointCentre (centrePoint)
open AgreementChain (sideInputs)
open VerticalWindowFamily (verticalWeight vertical_weight_at vertWindow vert_window_at)
open VerticalDominationPower (step_power_three)
open VerticalDominationRows (imaginaryTerms subst_imaginaryTerms imaginary_term_at)
open VerticalDominationCentre (weighted_node stage_zero_centre)
open VerticalMassFormat (massBounded)
open VerticalMassFamily (massPayments massInputs mass_side_of_inputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The rows against three times the starting weights -/

/-- One node: `boundBy (w_i(t,x)) (3·W_i(x))` for `t ≤ 2^p`. -/
theorem stage_mass_node (W a : PTm 2) (Kp : PTm 1) (i t x R p : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p)
    (ht : Γ ⊢[PRAAx] le t (pw two p))
    (hw : Γ ⊢[PRAAx] positive (inst2 W i x))
    (ha : Γ ⊢[PRAAx] bounded (inst2 a i x) R one) (himag : Γ ⊢[PRAAx] imaginary (inst2 a i x)) :
    Γ ⊢[PRAAx] boundBy (inst2 (verticalWeight W a Kp) i (pairT t x))
      (inst2 (multiplyBody W) i (pairT (radiusPoint (num 3) one) x)) :=
  GaussianPositiveRadiusFiniteSum.bound_congr (vertical_weight_at W a Kp i t x).eqSymm
    (multiply_body_at W _ i x).eqSymm
    (weighted_node _ _ _ _ (le_refl one) hw
      (step_power_three (inst2 a i x) R p (inst1 Kp x) t hR hK ha himag ht))

/-- The rows `boundBy (w_i(t,x)) (3·W_i(x))`, `i < N`, at a stage `t ≤ 2^p`. -/
theorem stage_mass_rows (W a : PTm 2) (Kp : PTm 1) (N t x R p : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p)
    (ht : Γ ⊢[PRAAx] le t (pw two p))
    (posW : Γ ⊢[PRAAx] positiveTerms W N x)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a N x R one)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a N x) :
    Γ ⊢[PRAAx] rowBounds (verticalWeight W a Kp) (multiplyBody W) N (pairT t x)
      (pairT (radiusPoint (num 3) one) x) := by
  unfold rowBounds
  ipra_enter [hi] with [hR, hK, ht, posW, rowsA, imagA] using [subst_summandsBounded, subst_pairT,
    subst_imaginaryTerms, subst_anchorDegree, subst_positiveTerms, subst_radiusPoint,
    LeanProofs.IPRA.PTm.subst_num]
  exact stage_mass_node W a Kp (var 0) _ _ _ _ hR hK ht (positive_term W _ _ (var 0) posW hi)
    (summand_bound_at a _ _ _ _ (var 0) rowsA hi) (imaginary_term_at a _ _ (var 0) imagA hi)

/-- **The mass of the weights of a stage `t ≤ 2^p`** is at most three times a bound `Bn/Bd` of the
sum of the starting weights: `massBounded` with every `Mn/Md ≥ 3·Bn/Bd`. -/
theorem stage_mass (W a : PTm 2) (Kp : PTm 1) (N t x R p Bn Bd Mn Md : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hBd : Γ ⊢[PRAAx] le one Bd) (hMd : Γ ⊢[PRAAx] le one Md)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p) (ht : Γ ⊢[PRAAx] le t (pw two p))
    (posW : Γ ⊢[PRAAx] positiveTerms W N x)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a N x R one)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a N x)
    (h0 : Γ ⊢[PRAAx] bounded (sum W N x) Bn Bd)
    (hM : Γ ⊢[PRAAx] le (num 3*Bn*Md) (Mn*Bd)) :
    Γ ⊢[PRAAx] massBounded (verticalWeight W a Kp) (multiplyBody W) N (pairT t x)
      (pairT (radiusPoint (num 3) one) x) Mn Md :=
  .andI (stage_mass_rows W a Kp N t x R p hR hK ht posW rowsA imagA)
    (bounded_radius_mono _ (num 3*Bn) (one*Bd) Mn Md (by ipra_pos) hMd (by ipra_le!)
      (bound_congr (sum_multiply W _ N x).eqSymm (.eqRefl _) (.eqRefl _)
        (bounded_product _ _ (num 3) one Bn Bd (le_refl one) hBd
          (radius_bounded (num 3) one (le_refl one)) h0)))

/-! ### Every stage of the schedule -/

/-- **The stage inputs of the mass form at every stage `t < T ≤ 2^q`, from one bound of the value
of the window at its first centre** and the payments. -/
theorem mass_of_centre_bound (W a : PTm 2) (Nw Kp : PTm 1) (Aw : PTm 3) (D : PR 3)
    (R q q0 Bn Bd Mn Md T P x : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hBd : Γ ⊢[PRAAx] le one Bd) (hMd : Γ ⊢[PRAAx] le one Md)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q) (hT : Γ ⊢[PRAAx] le T (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms W (inst1 Nw x) x)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a (inst1 Nw x) x)
    (h0 : Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow W a Nw Kp) zero q0 x) centrePoint) Bn Bd)
    (hM : Γ ⊢[PRAAx] le (num 3*Bn*Md) (Mn*Bd))
    (pay : Γ ⊢[PRAAx] massPayments Aw D R q Mn Md T P x) :
    Γ ⊢[PRAAx] massInputs W a (multiplyBody W) Nw Kp Aw D R q Mn Md
      (pairT (radiusPoint (num 3) one) x) T P x := by
  have hsum : Γ ⊢[PRAAx] bounded (sum W (inst1 Nw x) x) Bn Bd := by
    rw [vert_window_at] at h0
    exact bound_congr (stage_zero_centre W a Kp _ _ x) (.eqRefl _) (.eqRefl _) h0
  unfold massInputs
  ipra_enter [hlt] with [hR, hBd, hMd, hK, hT, posW, rowsA, imagA, hsum, hM] using
    [subst_summandsBounded, subst_imaginaryTerms, subst_positiveTerms, subst_anchorDegree,
      subst_bounded, subst_pairT, subst_radiusPoint, LeanProofs.IPRA.PTm.subst_num]
  exact .andI
    (stage_mass W a Kp _ (var 0) _ _ _ _ _ _ _ hR hBd hMd hK (by ipra_le!) posW rowsA imagA hsum hM)
    (pay.allOpen.wk.impE hlt)

/-- **The window side of the agreement chain from one bound at the first centre.** -/
theorem mass_side_of_centre_bound (W a : PTm 2) (Nw Kp : PTm 1) (Aw : PTm 3) (D : PR 3)
    (R q q0 Bn Bd Mn Md T P x : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hBd : Γ ⊢[PRAAx] le one Bd) (hMd : Γ ⊢[PRAAx] le one Md)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q) (hT : Γ ⊢[PRAAx] le T (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms W (inst1 Nw x) x)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a (inst1 Nw x) x)
    (h0 : Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow W a Nw Kp) zero q0 x) centrePoint) Bn Bd)
    (hM : Γ ⊢[PRAAx] le (num 3*Bn*Md) (Mn*Bd))
    (pay : Γ ⊢[PRAAx] massPayments Aw D R q Mn Md T P x) :
    Γ ⊢[PRAAx] sideInputs (vertWindow W a Nw Kp) (onDatum Kp) Aw D T P x :=
  mass_side_of_inputs W a (multiplyBody W) Nw Kp Aw D R q Mn Md _ T P x hR hMd hK rowsA
    (mass_of_centre_bound W a Nw Kp Aw D R q q0 Bn Bd Mn Md T P x hR hBd hMd hK hT posW rowsA imagA
      h0 hM pay)

/-- The instance `Mn/Md = 3·Bn/Bd`: the payments are `3·Bn·3^R ≤ Aw(t,p,x)·Bd` and
`3·Bn·2^(k+2) ≤ Bd·2^q` at every stage `t < T`. -/
theorem mass_side_of_centre_three (W a : PTm 2) (Nw Kp : PTm 1) (Aw : PTm 3) (D : PR 3)
    (R q q0 Bn Bd T P x : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hBd : Γ ⊢[PRAAx] le one Bd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q) (hT : Γ ⊢[PRAAx] le T (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms W (inst1 Nw x) x)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a (inst1 Nw x) x)
    (h0 : Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow W a Nw Kp) zero q0 x) centrePoint) Bn Bd)
    (pay : Γ ⊢[PRAAx] massPayments Aw D R q (num 3*Bn) Bd T P x) :
    Γ ⊢[PRAAx] sideInputs (vertWindow W a Nw Kp) (onDatum Kp) Aw D T P x :=
  mass_side_of_centre_bound W a Nw Kp Aw D R q q0 Bn Bd (num 3*Bn) Bd T P x hR hBd hBd hK hT posW
    rowsA imagA h0 (le_refl _) pay

#print axioms stage_mass
#print axioms mass_of_centre_bound
#print axioms mass_side_of_centre_bound
#print axioms mass_side_of_centre_three

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalMassCentre

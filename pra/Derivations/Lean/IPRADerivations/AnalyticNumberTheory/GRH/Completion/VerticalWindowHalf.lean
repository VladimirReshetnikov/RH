import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalWindowExponential
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadGermHalf

/-!
# A finite quadrature with complex weights and arguments: cap and change of centre

Notation of `HeadGermHalf`: for weight and argument programs `w`, `a` of `(node, datum)`,

  `F_y = buffer w a d N y`,   `F_y(ζ) = Σ_{i<N} w_i(y)·E_{d+1}(ζ·a_i(y))`

(`FinitePolePilotTail.buffer_as_nodes`, exact for arbitrary Gaussian rational `w_i`, `a_i`). In a
chart with centre `c` and step vector `m` of an exponential sum `Σ_i W_i·e^{−ℓ_i s}` the weights are
`w_i = W_i·e^{−ℓ_i c}` and the arguments are `a_i = −ℓ_i·m`: for a complex step vector both are
complex. `HeadGermHalf.half_overlap` (through `WideCapOverlap.stage_overlap`) needs nonnegative real
weights and arguments, the truncation guard and the kernel recentring. Here they are replaced by

* a bound `R` of the arguments on the node range (`|a_i(y)| ≤ R`, `1 ≤ R`);
* the degree of the addition law, `d = anchorDegree R p = 16·(2R² + 2R + p + 40)`, the same at
  both centres;
* the exact relation between the data of consecutive centres, `verticalStep w a N d y y'`:
  for every `i < N`

      `w_i(y') ≐ w_i(y)·E_{d+1}(a_i(y)/2)`   and   `a_i(y') ≐ a_i(y)`.

  It is a definition of the next weights, not an estimate: no logarithm or kernel is compared.

Results, for arbitrary terms in an arbitrary context:

* `vertical_half_cap`: if `|w_i(y)| ≤ Wn/Wd` and `|a_i(y)| ≤ A` for `i < N`, then on `|ζ| ≤ 3/4`
  `|F_y(ζ)| ≤ N·Wn·3^A/Wd`, at every degree (`HeadGermHalf.half_cap_point`; no sign condition);
  `vertical_half_cap_unit`: the same with denominator one, for every `Aw` with
  `N·Wn·3^A ≤ Aw·Wd`;
* `overlap_node`: one node of the change of centre, error `Wn/(Wd·2^p)`
  (`VerticalWindowExponential.node_step`);
* `vertical_half_overlap`: **the change of centre.** With the three items above and
  `N·Wn·2^e ≤ Wd·2^p`:

      `chartOverlap (buffer w a d N y') (buffer w a d N y) e`,

  i.e. `|F_{y'}(v/8) − F_y((4+v)/8)| ≤ 2^-e` for `|v| ≤ 1`. The error is the sum over the nodes of
  `|w_i|·2^-p` (`GaussianRationalRiemannRefinement.sum_distance`).

Not proved here (named hypotheses): the bounds of the weights and of the arguments on the node
range, `1 ≤ R`, the degree equation, `verticalStep`, and the payment `N·Wn·2^e ≤ Wd·2^p`. The cap
`N·Wn·3^A/Wd` is crude: it uses the sum of the moduli of the weights and `3^A` for every node; the
cap by the real quadrature with the weights `|w_i|` and the arguments `|a_i|` (domination) is not
in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalWindowHalf

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalExponentialTail (scalarPrefix)
open GaussianRationalHorner (evaluate qadd qmul positive_product subst_qmul subst_qadd)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalPolynomialExponential (scalarBody scalarSum subst_scalarSum)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open FinitePolePilotChain (diskCap disk_cap_at)
open FinitePolePilotTail (nodeBody nodeData subst_nodeData buffer_as_nodes node_at)
open FinitePolePilotTransfer (chartOverlap)
open PrimeRemainderLaplaceCoefficientBuffer (buffer subst_buffer)
open AnchorGermOverlap (anchorDegree subst_anchorDegree)
open HeadGermHalf (half_cap_point)
open VerticalWindowExponential (node_step)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The relation between the data of consecutive centres -/

/-- The data of the next centre: for every node `i < N`, `w_i(y') ≐ w_i(y)·E_{d+1}(a_i(y)/2)` and
`a_i(y') ≐ a_i(y)`. -/
def verticalStep (weight argument : PTm 2) (N d y y' : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    ((inst2 weight (var 0) (Syn.shift y') ≐
        qmul (inst2 weight (var 0) (Syn.shift y))
          (scalarSum (qmul (inst2 argument (var 0) (Syn.shift y)) LogDerivGermOverlap.half) (Syn.shift d))) ⋏
      (inst2 argument (var 0) (Syn.shift y') ≐ inst2 argument (var 0) (Syn.shift y))))
ipra_subst verticalStep [Syn.shift_subst, Syn.subst_shift, subst_scalarSum, subst_qmul,
  LogDerivGermOverlap.subst_half]

theorem step_at (weight argument : PTm 2) (N d y y' i : PTm n)
    (h : Γ ⊢[PRAAx] verticalStep weight argument N d y y') (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] (inst2 weight i y' ≐
        qmul (inst2 weight i y) (scalarSum (qmul (inst2 argument i y) LogDerivGermOverlap.half) d)) ⋏
      (inst2 argument i y' ≐ inst2 argument i y) := by
  ipra_elim h at i with [hi] using [verticalStep, subst_scalarSum, subst_qmul, LogDerivGermOverlap.subst_half]

/-! ### The cap -/

private theorem four_positive : Γ ⊢[PRAAx] le one (num 4 : PTm n) := by ipra_pos

/-- **The cap on `|ζ| ≤ 3/4`**, uniform in the degree: `|F_y(ζ)| ≤ N·Wn·3^A/Wd` from
`|w_i| ≤ Wn/Wd` and `|a_i| ≤ A` on the node range. No sign condition. -/
theorem vertical_half_cap (weight argument : PTm 2) (N d y A Wn Wd : PTm n)
    (hWd : Γ ⊢[PRAAx] le one Wd)
    (rowsW : Γ ⊢[PRAAx] summandsBounded weight N y Wn Wd)
    (rowsA : Γ ⊢[PRAAx] summandsBounded argument N y A one) :
    Γ ⊢[PRAAx] diskCap (buffer weight argument d N y) (num 3) (num 4) (N*(Wn*pw (num 3) (one*A))) Wd := by
  unfold diskCap
  ipra_enter [hz] with [hWd, rowsW, rowsA] using [subst_summandsBounded, subst_buffer, LeanProofs.IPRA.PTm.subst_num]
  exact half_cap_point weight argument _ _ _ (var 0) one _ _ _ hWd rowsW rowsA
    (bounded_radius_mono _ _ _ _ _ four_positive (le_refl one) (by ipra_le!) hz)

/-- The cap with denominator one, for every `Aw` with `N·Wn·3^A ≤ Aw·Wd`. -/
theorem vertical_half_cap_unit (weight argument : PTm 2) (N d y A Wn Wd Aw : PTm n)
    (hWd : Γ ⊢[PRAAx] le one Wd)
    (rowsW : Γ ⊢[PRAAx] summandsBounded weight N y Wn Wd)
    (rowsA : Γ ⊢[PRAAx] summandsBounded argument N y A one)
    (hA : Γ ⊢[PRAAx] le (N*(Wn*pw (num 3) (one*A))) (Aw*Wd)) :
    Γ ⊢[PRAAx] diskCap (buffer weight argument d N y) (num 3) (num 4) Aw one := by
  have cap := vertical_half_cap weight argument N d y A Wn Wd hWd rowsW rowsA
  unfold diskCap
  ipra_enter [hz] with [hWd, cap, hA] using [FinitePolePilotChain.subst_diskCap, subst_buffer,
    LeanProofs.IPRA.PTm.subst_num]
  exact bounded_radius_mono _ _ _ _ _ hWd (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) hA)
    (disk_cap_at _ _ _ _ _ (var 0) cap hz)

/-! ### The change of centre -/

/-- **One node of the change of centre**: the node `i` of the chart about the next centre at
`v/8` against the node `i` of the current chart at `(4+v)/8`, error `Wn/(Wd·2^p)`. -/
theorem overlap_node (weight argument : PTm 2) (N d y y' R p Wn Wd i v : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hWd : Γ ⊢[PRAAx] le one Wd)
    (hd : Γ ⊢[PRAAx] d ≐ anchorDegree R p)
    (rowsW : Γ ⊢[PRAAx] summandsBounded weight N y Wn Wd)
    (rowsA : Γ ⊢[PRAAx] summandsBounded argument N y R one)
    (step : Γ ⊢[PRAAx] verticalStep weight argument N d y y')
    (hi : Γ ⊢[PRAAx] lt i N) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 (nodeBody weight argument) i (nodeData (succ d) (qmul (radiusPoint one (num 8)) v) y'))
      (inst2 (nodeBody weight argument) i
        (nodeData (succ d) (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)) y))
      Wn (Wd*unit p) := by
  have hwi := summand_bound_at weight N y Wn Wd i rowsW hi
  have hai := summand_bound_at argument N y R one i rowsA hi
  have st := step_at weight argument N d y y' i step hi
  have hK : Γ ⊢[PRAAx] succ d ≐ succ (GaussianScalarExponentialProductTail.rectangleCutoff R p) :=
    congrSucc hd
  have new := (node_at (Γ := Γ) weight argument i (succ d) (qmul (radiusPoint one (num 8)) v) y').eqTrans
    (qmul_congr
      (st.andE₁.eqTrans (qmul_congr (.eqRefl _)
        (GaussianRationalFiniteSum.sum_index_congr scalarBody hK (.eqRefl _))))
      (GaussianRationalFiniteSum.sum_index_congr scalarBody hK (qmul_congr (.eqRefl _) st.andE₂)))
  have old := (node_at (Γ := Γ) weight argument i (succ d)
      (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)) y).eqTrans
    (qmul_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_index_congr scalarBody hK (.eqRefl _)))
  exact distance_congr new.eqSymm old.eqSymm (.eqRefl _) (.eqRefl _)
    (node_step (inst2 weight i y) (inst2 argument i y) R p v Wn Wd hR hWd hwi hai hv)

/-- The change of centre at one chart point. -/
theorem overlap_point (weight argument : PTm 2) (N d y y' R p Wn Wd e v : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hWd : Γ ⊢[PRAAx] le one Wd)
    (hd : Γ ⊢[PRAAx] d ≐ anchorDegree R p)
    (rowsW : Γ ⊢[PRAAx] summandsBounded weight N y Wn Wd)
    (rowsA : Γ ⊢[PRAAx] summandsBounded argument N y R one)
    (step : Γ ⊢[PRAAx] verticalStep weight argument N d y y')
    (pay : Γ ⊢[PRAAx] le (N*Wn*unit e) (Wd*unit p))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (buffer weight argument d N y') (qmul (radiusPoint one (num 8)) v))
      (evaluate (buffer weight argument d N y)
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      one (unit e) := by
  have rows : Γ ⊢[PRAAx] termsDistance (nodeBody weight argument) (nodeBody weight argument) N
      (nodeData (succ d) (qmul (radiusPoint one (num 8)) v) y')
      (nodeData (succ d) (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)) y)
      Wn (Wd*unit p) := by
    unfold termsDistance
    ipra_enter [hi] with [hR, hWd, hd, rowsW, rowsA, step, hv] using [subst_summandsBounded,
      subst_verticalStep, subst_bounded, subst_nodeData, subst_qmul, subst_qadd, subst_radiusPoint,
      subst_unit, subst_anchorDegree, LeanProofs.IPRA.PTm.subst_num]
    exact overlap_node weight argument _ _ _ _ _ _ _ _ (var 0) _ hR hWd hd rowsW rowsA step hi hv
  have hden := positive_product Wd (unit p) hWd (unit_positive (Γ := Γ) p)
  exact distance_radius_mono _ _ (N*Wn) (Wd*unit p) one (unit e) hden (unit_positive e)
    (le_congr (.eqRefl _) (one_mul _).eqSymm pay)
    (distance_congr (buffer_as_nodes weight argument d N y' _).eqSymm
      (buffer_as_nodes weight argument d N y _).eqSymm (.eqRefl _) (.eqRefl _)
      (sum_distance _ _ N _ _ Wn (Wd*unit p) hden rows))

/-- **The change of centre of a quadrature with complex weights and arguments over a fixed node
range.** If `1 ≤ R`, `|a_i(y)| ≤ R` and `|w_i(y)| ≤ Wn/Wd` on the node range, the degree is
`d = anchorDegree R p`, the data of the next centre are `w_i(y') ≐ w_i(y)·E_{d+1}(a_i(y)/2)`,
`a_i(y') ≐ a_i(y)`, and `N·Wn·2^e ≤ Wd·2^p`, then the chart about the next centre and the current
chart satisfy the change of centre with error `2^-e`. -/
theorem vertical_half_overlap (weight argument : PTm 2) (N d y y' R p Wn Wd e : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hWd : Γ ⊢[PRAAx] le one Wd)
    (hd : Γ ⊢[PRAAx] d ≐ anchorDegree R p)
    (rowsW : Γ ⊢[PRAAx] summandsBounded weight N y Wn Wd)
    (rowsA : Γ ⊢[PRAAx] summandsBounded argument N y R one)
    (step : Γ ⊢[PRAAx] verticalStep weight argument N d y y')
    (pay : Γ ⊢[PRAAx] le (N*Wn*unit e) (Wd*unit p)) :
    Γ ⊢[PRAAx] chartOverlap (buffer weight argument d N y') (buffer weight argument d N y) e := by
  unfold chartOverlap
  ipra_enter [hv] with [hR, hWd, hd, rowsW, rowsA, step, pay] using [subst_summandsBounded,
    subst_verticalStep, subst_buffer, subst_radiusPoint, subst_unit, subst_anchorDegree,
    LeanProofs.IPRA.PTm.subst_num]
  exact overlap_point weight argument _ _ _ _ _ _ _ _ _ (var 0) hR hWd hd rowsW rowsA step pay hv

#print axioms vertical_half_cap_unit
#print axioms vertical_half_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalWindowHalf

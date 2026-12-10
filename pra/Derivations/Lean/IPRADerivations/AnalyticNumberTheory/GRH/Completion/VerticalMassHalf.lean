import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalMassFormat
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalWindowHalf

/-!
# A finite quadrature with complex weights and arguments: cap and change of centre from the mass

Notation of `VerticalWindowHalf`: `F_y = buffer w a d N y`, `F_y(ζ) = Σ_{i<N} w_i(y)·E_{d+1}(ζ·a_i(y))`,
and `verticalStep w a N d y y'` (the data of the next centre: `w_i(y') ≐ w_i(y)·E_{d+1}(a_i(y)/2)`,
`a_i(y') ≐ a_i(y)`). `VerticalWindowHalf.vertical_half_cap_unit` and `vertical_half_overlap` assume
rows `|w_i(y)| ≤ Wn/Wd` and pay `N·Wn`: the node count times the largest weight. Here the rows
are replaced by `VerticalMassFormat.massBounded w m N y z Mn Md` (a majorant `m_i(z)` of nonnegative
reals with `|w_i(y)| ≤ m_i(z)` and `Σ_{i<N} m_i(z) ≤ Mn/Md`) and the payments by `Mn/Md`. The node
count `N` occurs only as the range of the sums.

Where the count entered. The cap: `HeadGermHalf.half_cap_point` bounds every node by
`Wn·3^A/Wd` and sums with `GaussianUniformFiniteSumBound.uniform_sum_bound` (`N·A/B` from a bound
`A/B` of every term). The change of centre: `VerticalWindowHalf.overlap_node` bounds the error of
the node `i` by `Wn/(Wd·2^p)` (`VerticalWindowExponential.node_step`: `|w_i|·ε`, `ε = 2^-p` the
error of the addition law of the truncated exponential) and `overlap_point` sums with
`GaussianRationalRiemannRefinement.sum_distance` (`N·A/D`). The error of the node is `|w_i|·ε`, so
the total is `(Σ|w_i|)·ε`; this is what is proved here.

## Results

* `mass_cap_node`, `mass_cap_point`: on `|ζ| ≤ ρ`, with `|a_i(y)| ≤ A` on the node range,
  `|F_y(ζ)| ≤ 3^(ρ·A)·Mn/Md`, at every degree; no sign condition on the weights or the arguments;
* `mass_wide_cap`: `diskCap F_y ρ one Aw one` for every `Aw` with `Mn·3^(ρ·A) ≤ Aw·Md` (the
  analogue of `VerticalAgreementModel.half_wide_cap`);
* `mass_half_cap`: **the cap on `|ζ| ≤ 3/4`**: `diskCap F_y 3 4 Aw one` for every `Aw` with
  `Mn·3^A ≤ Aw·Md` (the analogue of `vertical_half_cap_unit`);
* `mass_overlap_node`: the node `i` of the change of centre: the difference of the node of the
  chart about the next centre at `v/8` and the node of the current chart at `(4+v)/8` is bounded
  by `(1/2^p)·m_i(z)`;
* `mass_overlap_point`, `mass_half_overlap`: **the change of centre.** With `1 ≤ R`, `|a_i(y)| ≤ R`,
  `d ≐ anchorDegree R p`, `verticalStep`, the mass bound at the current centre `y` and
  `Mn·2^e ≤ Md·2^p`:

      `chartOverlap (buffer w a d N y') (buffer w a d N y) e`.

  Only the mass at the current centre `y` is used; the weights of the next centre enter through
  `verticalStep`.

Not proved here (named hypotheses): the mass bound, the bound of the arguments on the node range,
`1 ≤ R`, `1 ≤ Md`, the degree equation, `verticalStep`, and the payments `Mn·3^A ≤ Aw·Md`,
`Mn·2^e ≤ Md·2^p`. The cap still uses `3^A` for every node.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalMassHalf

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianPositiveRadiusFiniteSum (boundBy rowBounds subst_rowBounds)
open GaussianPositiveRadiusSumDistance (rowDistances subst_rowDistances)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (multiplyBody)
open GaussianRationalHorner (evaluate qadd qmul subst_qmul subst_qadd)
open GaussianRationalMetric (bounded distanceBounded qsub subst_bounded)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianScalarExponentialProductTail (rectangleCutoff)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTail (nodeBody nodeData subst_nodeData buffer_as_nodes node_at)
open FinitePolePilotTransfer (chartOverlap)
open PrimeRemainderLaplaceCoefficientBuffer (buffer subst_buffer)
open AnchorGermOverlap (anchorDegree subst_anchorDegree)
open VerticalWindowExponential (node_addition)
open VerticalWindowHalf (verticalStep subst_verticalStep step_at)
open VerticalMassFormat (massBounded subst_massBounded mass_row_at scaled_row mass_scaled_sum
  mass_scaled_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The cap -/

/-- One node of the cap: for `|ζ| ≤ ρ`, `|a_i(y)| ≤ A` and `boundBy (w_i(y)) (m_i(z))`, the node
`w_i(y)·E_{d+1}(ζ·a_i(y))` is bounded by `3^(ρ·A)·m_i(z)`. -/
theorem mass_cap_node (weight argument m : PTm 2) (d y z ζ ρ A i : PTm n)
    (hw : Γ ⊢[PRAAx] boundBy (inst2 weight i y) (inst2 m i z))
    (ha : Γ ⊢[PRAAx] bounded (inst2 argument i y) A one)
    (hζ : Γ ⊢[PRAAx] bounded ζ ρ one) :
    Γ ⊢[PRAAx] boundBy (inst2 (nodeBody weight argument) i (nodeData (succ d) ζ y))
      (inst2 (multiplyBody m) i (pairT (radiusPoint (pw (num 3) (ρ*A)) one) z)) :=
  GaussianPositiveRadiusFiniteSum.bound_congr (node_at weight argument i (succ d) ζ y).eqSymm
    (.eqRefl _)
    (scaled_row m _ _ _ one i z (le_refl one) hw
      (GaussianPositiveExponentialMajorant.disk_bound _ _ d
        (bound_congr (.eqRefl _) (.eqRefl _) (one_mul one)
          (bounded_product ζ _ ρ one A one (le_refl one) (le_refl one) hζ ha))))

/-- **One point of the cap**: `|F_y(ζ)| ≤ 3^(ρ·A)·Mn/Md` for `|ζ| ≤ ρ`. -/
theorem mass_cap_point (weight argument m : PTm 2) (N d y z ζ ρ A Mn Md : PTm n)
    (hMd : Γ ⊢[PRAAx] le one Md)
    (mass : Γ ⊢[PRAAx] massBounded weight m N y z Mn Md)
    (rowsA : Γ ⊢[PRAAx] summandsBounded argument N y A one)
    (hζ : Γ ⊢[PRAAx] bounded ζ ρ one) :
    Γ ⊢[PRAAx] bounded (evaluate (buffer weight argument d N y) ζ)
      (pw (num 3) (ρ*A)*Mn) (one*Md) := by
  refine bound_congr (buffer_as_nodes weight argument d N y ζ).eqSymm (.eqRefl _) (.eqRefl _)
    (mass_scaled_sum (nodeBody weight argument) m N (nodeData (succ d) ζ y) z _ one Mn Md
      (le_refl one) hMd ?_ mass.andE₂)
  unfold rowBounds
  ipra_enter [hi] with [mass, rowsA, hζ] using [subst_massBounded, subst_summandsBounded,
    subst_bounded, subst_nodeData, subst_radiusPoint, LeanProofs.IPRA.PTm.subst_num]
  exact mass_cap_node weight argument m _ _ _ _ _ _ (var 0)
    (mass_row_at weight m _ _ _ _ _ (var 0) mass hi)
    (summand_bound_at argument _ _ _ _ (var 0) rowsA hi) hζ

/-- **The cap on `|ζ| ≤ ρ`** with denominator one, for every `Aw` with `Mn·3^(ρ·A) ≤ Aw·Md`. -/
theorem mass_wide_cap (weight argument m : PTm 2) (N d y z ρ A Mn Md Aw : PTm n)
    (hMd : Γ ⊢[PRAAx] le one Md)
    (mass : Γ ⊢[PRAAx] massBounded weight m N y z Mn Md)
    (rowsA : Γ ⊢[PRAAx] summandsBounded argument N y A one)
    (hA : Γ ⊢[PRAAx] le (Mn*pw (num 3) (ρ*A)) (Aw*Md)) :
    Γ ⊢[PRAAx] diskCap (buffer weight argument d N y) ρ one Aw one := by
  unfold diskCap
  ipra_enter [hz] with [hMd, mass, rowsA, hA] using [subst_massBounded, subst_summandsBounded,
    subst_buffer, LeanProofs.IPRA.PTm.subst_num]
  exact bounded_radius_mono _ _ _ _ _ (by ipra_pos) (le_refl one) (by ipra_le!)
    (mass_cap_point weight argument m _ _ _ _ (var 0) _ _ _ _ hMd mass rowsA hz)

/-- **The cap on `|ζ| ≤ 3/4`** with denominator one, for every `Aw` with `Mn·3^A ≤ Aw·Md`. -/
theorem mass_half_cap (weight argument m : PTm 2) (N d y z A Mn Md Aw : PTm n)
    (hMd : Γ ⊢[PRAAx] le one Md)
    (mass : Γ ⊢[PRAAx] massBounded weight m N y z Mn Md)
    (rowsA : Γ ⊢[PRAAx] summandsBounded argument N y A one)
    (hA : Γ ⊢[PRAAx] le (Mn*pw (num 3) A) (Aw*Md)) :
    Γ ⊢[PRAAx] diskCap (buffer weight argument d N y) (num 3) (num 4) Aw one := by
  have hA' : Γ ⊢[PRAAx] le (Mn*pw (num 3) (one*A)) (Aw*Md) :=
    le_congr (congrMul (.eqRefl _) (congrAp2 powF (one_mul A).eqSymm (.eqRefl _))) (.eqRefl _) hA
  unfold diskCap
  ipra_enter [hz] with [hMd, mass, rowsA, hA'] using [subst_massBounded, subst_summandsBounded,
    subst_buffer, LeanProofs.IPRA.PTm.subst_num]
  exact bounded_radius_mono _ _ _ _ _ (by ipra_pos) (le_refl one) (by ipra_le!)
    (mass_cap_point weight argument m _ _ _ _ (var 0) one _ _ _ hMd mass rowsA
      (bounded_radius_mono _ _ _ _ _ (by ipra_pos) (le_refl one) (by ipra_le!) hz))

/-! ### The change of centre -/

/-- **One node of the change of centre**: the node `i` of the chart about the next centre at `v/8`
minus the node `i` of the current chart at `(4+v)/8` is bounded by `(1/2^p)·m_i(z)`. -/
theorem mass_overlap_node (weight argument m : PTm 2) (N d y y' z R p i v : PTm n)
    (hR : Γ ⊢[PRAAx] le one R)
    (hd : Γ ⊢[PRAAx] d ≐ anchorDegree R p)
    (hw : Γ ⊢[PRAAx] boundBy (inst2 weight i y) (inst2 m i z))
    (ha : Γ ⊢[PRAAx] bounded (inst2 argument i y) R one)
    (step : Γ ⊢[PRAAx] verticalStep weight argument N d y y')
    (hi : Γ ⊢[PRAAx] lt i N) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] boundBy
      (qsub
        (inst2 (nodeBody weight argument) i (nodeData (succ d) (qmul (radiusPoint one (num 8)) v) y'))
        (inst2 (nodeBody weight argument) i
          (nodeData (succ d) (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)) y)))
      (inst2 (multiplyBody m) i (pairT (radiusPoint one (unit p)) z)) := by
  have st := step_at weight argument N d y y' i step hi
  have hK : Γ ⊢[PRAAx] succ d ≐ succ (rectangleCutoff R p) := congrSucc hd
  have eX := (node_at weight argument i (succ d) (qmul (radiusPoint one (num 8)) v) y').eqTrans
    (qmul_congr
      (st.andE₁.eqTrans (qmul_congr (.eqRefl _)
        (GaussianRationalFiniteSum.sum_index_congr scalarBody hK (.eqRefl _))))
      (GaussianRationalFiniteSum.sum_index_congr scalarBody hK (qmul_congr (.eqRefl _) st.andE₂)))
  have eY := (node_at weight argument i (succ d)
      (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)) y).eqTrans
    (qmul_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_index_congr scalarBody hK (.eqRefl _)))
  have core := scaled_row m (inst2 weight i y) _ one (unit p) i z (unit_positive p) hw
    (node_addition (inst2 argument i y) R p v hR ha hv)
  exact GaussianPositiveRadiusFiniteSum.bound_congr
    (((multiplication_difference _ _ _).eqSymm.eqTrans
      (qsub_congr (qmul_associative _ _ _).eqSymm (.eqRefl _))).eqTrans
        (qsub_congr eX.eqSymm eY.eqSymm))
    (.eqRefl _) core

/-- The change of centre at one chart point. -/
theorem mass_overlap_point (weight argument m : PTm 2) (N d y y' z R p Mn Md e v : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hMd : Γ ⊢[PRAAx] le one Md)
    (hd : Γ ⊢[PRAAx] d ≐ anchorDegree R p)
    (mass : Γ ⊢[PRAAx] massBounded weight m N y z Mn Md)
    (rowsA : Γ ⊢[PRAAx] summandsBounded argument N y R one)
    (step : Γ ⊢[PRAAx] verticalStep weight argument N d y y')
    (pay : Γ ⊢[PRAAx] le (Mn*unit e) (Md*unit p))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (buffer weight argument d N y') (qmul (radiusPoint one (num 8)) v))
      (evaluate (buffer weight argument d N y)
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      one (unit e) := by
  have hden : Γ ⊢[PRAAx] le one (unit p*Md) := by ipra_pos
  exact distance_radius_mono _ _ (one*Mn) (unit p*Md) one (unit e) hden (by ipra_pos) (by ipra_le!)
    (distance_congr (buffer_as_nodes weight argument d N y' _).eqSymm
      (buffer_as_nodes weight argument d N y _).eqSymm (.eqRefl _) (.eqRefl _)
      (mass_scaled_distance _ _ m N _ _ z one (unit p) Mn Md (unit_positive p) hMd (by
        unfold rowDistances
        ipra_enter [hi] with [hR, hd, mass, rowsA, step, hv] using [subst_massBounded,
          subst_summandsBounded, subst_verticalStep, subst_bounded, subst_nodeData, subst_qmul,
          subst_qadd, subst_radiusPoint, subst_unit, subst_anchorDegree,
          LeanProofs.IPRA.PTm.subst_num]
        exact mass_overlap_node weight argument m _ _ _ _ _ _ _ (var 0) _ hR hd
          (mass_row_at weight m _ _ _ _ _ (var 0) mass hi)
          (summand_bound_at argument _ _ _ _ (var 0) rowsA hi) step hi hv) mass.andE₂))

/-- **The change of centre of a quadrature with complex weights and arguments, from the mass.**
If `1 ≤ R`, `|a_i(y)| ≤ R` on the node range, the mass of the weights at `y` is at most `Mn/Md`,
the degree is `d = anchorDegree R p`, the data of the next centre are
`w_i(y') ≐ w_i(y)·E_{d+1}(a_i(y)/2)`, `a_i(y') ≐ a_i(y)`, and `Mn·2^e ≤ Md·2^p`, then the chart about
the next centre and the current chart satisfy the change of centre with error `2^-e`. -/
theorem mass_half_overlap (weight argument m : PTm 2) (N d y y' z R p Mn Md e : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hMd : Γ ⊢[PRAAx] le one Md)
    (hd : Γ ⊢[PRAAx] d ≐ anchorDegree R p)
    (mass : Γ ⊢[PRAAx] massBounded weight m N y z Mn Md)
    (rowsA : Γ ⊢[PRAAx] summandsBounded argument N y R one)
    (step : Γ ⊢[PRAAx] verticalStep weight argument N d y y')
    (pay : Γ ⊢[PRAAx] le (Mn*unit e) (Md*unit p)) :
    Γ ⊢[PRAAx] chartOverlap (buffer weight argument d N y') (buffer weight argument d N y) e := by
  unfold chartOverlap
  ipra_enter [hv] with [hR, hMd, hd, mass, rowsA, step, pay] using [subst_massBounded,
    subst_summandsBounded, subst_verticalStep, subst_buffer, subst_radiusPoint, subst_unit,
    subst_anchorDegree, LeanProofs.IPRA.PTm.subst_num]
  exact mass_overlap_point weight argument m _ _ _ _ _ _ _ _ _ _ (var 0) hR hMd hd mass rowsA step
    pay hv

#print axioms mass_wide_cap
#print axioms mass_half_cap
#print axioms mass_half_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalMassHalf

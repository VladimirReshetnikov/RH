import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalTurnChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadGermFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumAnchor

/-!
# Turning an agreement of two charts into a direction: the starting agreement of a vertical chain

## The situation

A continuation along the real axis ends at a centre `c₀` with an agreement of the window chart `F`
and the chart `C` of the model, both in the chart variable of the real step `μ` (`z = c₀ + μ·ζ`):
`FinitePolePilotDisk.innerAgreement F C p`, i.e. `|F(u/8) − C(u/8)| ≤ 2^-p` for `|u| ≤ 1`
(`HeadGermAgreement.headed_agreement`). A path that leaves `c₀` in the direction `v`, `|v| ≤ 1`,
has the step `μ·v`, and its charts at `c₀` are the same functions read in the direction `v`:
`F'(ζ) = F(ζ·v)`, `C'(ζ) = C(ζ·v)`.

## Which form of agreement turns

* The agreement on the inner disk of ONE centre turns: `|ζ·v| ≤ |ζ|`, so the inner disk goes into
  itself (`turned_inner`). This is the form the chain of `WideTransformChain.pair_chain` starts
  from (`WideTransformPair.pair_rows_of_disk` makes the coefficient table of it).
* The value at the centre alone does not suffice: the chain starts from the coefficient table.
* `FinitePolePilotTransfer.chartOverlap New Old e` (`|New(v'/8) − Old((4+v')/8)| ≤ 2^-e`) does NOT
  turn: it compares charts of two centres half a step apart, and after the turn the old chart is
  read at `v/2 + v·v'/8`, which is not a point `(4+v'')/8` unless `v = 1`. No statement for
  `chartOverlap` is made here.

## Notation

* `turnedChart New Old v`: `New(ζ) ≐ Old(ζ·v)` at every `ζ` (equation of values, as in
  `VerticalTurnChart`; no equation between coefficient lists);
* `turnedClose New Old v p`: `|New(u/8) − Old((u/8)·v)| ≤ 2^-p` for `|u| ≤ 1`.

## Results (arbitrary terms, arbitrary context)

* `turned_inner`: **`innerAgreement F C p`, `turnedChart F' F v`, `turnedChart C' C v`, `|v| ≤ 1`
  give `innerAgreement F' C' p`**: same precision, same disk;
* `turned_inner_close`: the same with `turnedClose C' C v (p+1)` for the second chart and
  `innerAgreement F C (p+1)`: precision `p`;
* suppliers of `turnedChart`: `dilated_turned` (`dilated P d (μ·v)` against `dilated P d μ`),
  hence `polar_turned` (the chart of the pole sum with the step `μ·v` at the same centre) and
  `anchor_turned` (the anchor germ with the rate `κ·v`); `scaled_turned`; `buffer_turned`
  (a quadrature with the arguments `v·b_i`, from `VerticalTurnChart.turned_evaluation`);
  `headed_turned` (the table `G − Hp + Hm`); `vert_window_turned` (the stage-zero chart of
  `VerticalWindowFamily.vertWindow`);
* `product_turned_close`: **the truncated product of two turned factors is `turnedClose` to the
  truncated product of the factors**, from the caps of the four factors on `|ζ| ≤ R`, `2 ≤ R`, and
  the two truncation guards at `p+1` (the truncation does not commute with the turn as an equation
  of values in the tree; the two tails are paid);
* `vertical_start`: **the starting agreement of the vertical chain.** From the agreement
  `innerAgreement (buffer W b K N x) (truncatedProduct (headedTable G Hp Hm K) H K K K) (p+1)` of
  the real quadrature `(W, b)` with a headed product, the turned factors `G'`, `Hp'`, `Hm'`, `H'`,
  `turnedTerms a b N x v` and `|v| ≤ 1`:
  `innerAgreement (vertWindow W a Nw Kp at (0, q, x)) (truncatedProduct (headedTable G' Hp' Hm' K)
  H' K K K) p`, with `K = Kp(x)`, `N = Nw(x)`.

Not proved here (named hypotheses): the agreement of the real quadrature (the last stage of the real
continuation, in the degree `Kp(x)` of the vertical family and with the weight program read at the
datum `x`); `turnedTerms`; `|v| ≤ 1`; the lengths; in `product_turned_close` and `vertical_start`
the caps of the factors on `|ζ| ≤ R` and the two guards.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalAgreementTurn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalCoefficientScaling (scaled subst_scaled evaluation_linearity)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same
  distance_symmetric)
open GaussianRationalHorner (evaluate qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalPolynomialDilation (dilated subst_dilated dilation_evaluation)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalTranslation (evaluate_congr)
open PrimeRemainderLaplaceCoefficientBuffer (buffer subst_buffer buffer_length)
open FinitePolePilotChain (diskCap subst_diskCap)
open FinitePolePilotDisk (innerAgreement subst_innerAgreement inner_at)
open ModelGermPole (unit_succ)
open ChartDictionaryGerms (productTable product_table_length product_table_evaluation)
open AnchorGermTruncation (truncationClose subst_truncationClose close_at)
open AnchorGermTable (anchorGerm expTable exp_length)
open AnchorGermProduct (truncatedProduct product_close)
open PoleSumChart (polarChart polarGerm polar_germ_length)
open HeadGermFactor (headedTable subst_headedTable headed_length headed_evaluation)
open VerticalWindowFamily (vertWindow vert_window_at)
open VerticalTurnArguments (turnedTerms subst_turnedTerms)
open VerticalTurnChart (turned_evaluation vert_window_stage_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Charts read in a direction -/

/-- `New(ζ) ≐ Old(ζ·v)` at every `ζ`: the chart `New` is the chart `Old` read in the direction
`v`. -/
def turnedChart (New Old v : PTm n) : Fm PTm n := .all
  (evaluate (Syn.shift New) (var 0) ≐ evaluate (Syn.shift Old) (qmul (var 0) (Syn.shift v)))
ipra_subst turnedChart [Syn.shift_subst, Syn.subst_shift]

theorem turned_at (New Old v ζ : PTm n) (h : Γ ⊢[PRAAx] turnedChart New Old v) :
    Γ ⊢[PRAAx] evaluate New ζ ≐ evaluate Old (qmul ζ v) := by
  ipra_elim h at ζ using [turnedChart]

/-- `|New(u/8) − Old((u/8)·v)| ≤ 2^-p` for `|u| ≤ 1`. -/
def turnedClose (New Old v p : PTm n) : Fm PTm n := .all
  (bounded (var 0) one one ⟶
    distanceBounded (evaluate (Syn.shift New) (qmul (radiusPoint one (num 8)) (var 0)))
      (evaluate (Syn.shift Old) (qmul (qmul (radiusPoint one (num 8)) (var 0)) (Syn.shift v)))
      one (unit (Syn.shift p)))
ipra_subst turnedClose [Syn.shift_subst, Syn.subst_shift]

theorem turned_close_at (New Old v p u : PTm n) (h : Γ ⊢[PRAAx] turnedClose New Old v p)
    (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate New (qmul (radiusPoint one (num 8)) u))
      (evaluate Old (qmul (qmul (radiusPoint one (num 8)) u) v)) one (unit p) := by
  ipra_elim h at u with [hu] using [turnedClose]

/-! ### Points -/

/-- `(u/8)·v ≐ (u·v)/8`. -/
theorem inner_point_turn (u v : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul (radiusPoint one (num 8)) u) v ≐ qmul (radiusPoint one (num 8)) (qmul u v) :=
  qmul_associative _ _ _

/-- The product of two points of the unit disk is in the unit disk. -/
theorem unit_product (u v : PTm n) (hu : Γ ⊢[PRAAx] bounded u one one)
    (hv : Γ ⊢[PRAAx] bounded v one one) : Γ ⊢[PRAAx] bounded (qmul u v) one one :=
  bound_congr (.eqRefl _) (one_mul one) (one_mul one)
    (bounded_product u v one one one one (le_refl one) (le_refl one) hu hv)

/-- `|u/8| ≤ 1` for `|u| ≤ 1`. -/
theorem inner_point_unit (u : PTm n) (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint one (num 8)) u) one one :=
  unit_product _ u
    (bounded_radius_mono _ one (num 8) one one (by ipra_pos) (le_refl one) (by ipra_le!)
      (radius_bounded one (num 8) (by ipra_pos))) hu

/-- `(μ·v)·ζ ≐ μ·(ζ·v)`. -/
theorem step_turn (μ v ζ : PTm n) : Γ ⊢[PRAAx] qmul (qmul μ v) ζ ≐ qmul μ (qmul ζ v) :=
  (qmul_associative μ v ζ).eqTrans (qmul_congr (.eqRefl μ) (qmul_commutative v ζ))

/-! ### The turn of an agreement on the inner disk -/

theorem turned_inner_point (F C F' C' v p u : PTm n)
    (hv : Γ ⊢[PRAAx] bounded v one one)
    (hF : Γ ⊢[PRAAx] turnedChart F' F v) (hC : Γ ⊢[PRAAx] turnedChart C' C v)
    (h : Γ ⊢[PRAAx] innerAgreement F C p) (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate F' (qmul (radiusPoint one (num 8)) u))
      (evaluate C' (qmul (radiusPoint one (num 8)) u)) one (unit p) :=
  distance_congr
    ((turned_at F' F v _ hF).eqTrans (evaluate_congr (.eqRefl _) (inner_point_turn u v))).eqSymm
    ((turned_at C' C v _ hC).eqTrans (evaluate_congr (.eqRefl _) (inner_point_turn u v))).eqSymm
    (.eqRefl _) (.eqRefl _) (inner_at F C p (qmul u v) h (unit_product u v hu hv))

/-- **The turning lemma.** An agreement `2^-p` of two charts on the inner disk of one centre gives
the agreement `2^-p` on the inner disk of the two charts read in a direction `v`, `|v| ≤ 1`. -/
theorem turned_inner (F C F' C' v p : PTm n)
    (hv : Γ ⊢[PRAAx] bounded v one one)
    (hF : Γ ⊢[PRAAx] turnedChart F' F v) (hC : Γ ⊢[PRAAx] turnedChart C' C v)
    (h : Γ ⊢[PRAAx] innerAgreement F C p) : Γ ⊢[PRAAx] innerAgreement F' C' p := by
  unfold innerAgreement
  ipra_enter [hu] with [hv, hF, hC, h] using [subst_bounded, subst_turnedChart, subst_innerAgreement,
    subst_radiusPoint, subst_unit]
  exact turned_inner_point _ _ _ _ _ _ (var 0) hv hF hC h hu

theorem turned_close_point (F C F' C' v p u : PTm n)
    (hv : Γ ⊢[PRAAx] bounded v one one)
    (hF : Γ ⊢[PRAAx] turnedChart F' F v) (hC : Γ ⊢[PRAAx] turnedClose C' C v (succ p))
    (h : Γ ⊢[PRAAx] innerAgreement F C (succ p)) (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate F' (qmul (radiusPoint one (num 8)) u))
      (evaluate C' (qmul (radiusPoint one (num 8)) u)) one (unit p) :=
  let hk := unit_positive (Γ := Γ) (succ p)
  distance_radius_mono _ _ (one+one) (unit (succ p)) one (unit p) hk (unit_positive p)
    (le_congr (by ipra_ring : Γ ⊢[PRAAx] two*unit p ≐ (one+one)*unit p)
      ((one_mul _).eqTrans (unit_succ p)).eqSymm (le_refl (two*unit p)))
    (distance_triangle_same _ _ _ one one (unit (succ p)) hk
      (distance_congr
        ((turned_at F' F v _ hF).eqTrans (evaluate_congr (.eqRefl _) (inner_point_turn u v))).eqSymm
        (evaluate_congr (.eqRefl _) (inner_point_turn u v)).eqSymm
        (.eqRefl _) (.eqRefl _) (inner_at F C (succ p) (qmul u v) h (unit_product u v hu hv)))
      (distance_symmetric _ _ _ _ hk (turned_close_at C' C v (succ p) u hC hu)))

/-- **The turning lemma with an approximately turned second chart**: precision `p` from the
agreement `2^-(p+1)` and `turnedClose` at `p+1`. -/
theorem turned_inner_close (F C F' C' v p : PTm n)
    (hv : Γ ⊢[PRAAx] bounded v one one)
    (hF : Γ ⊢[PRAAx] turnedChart F' F v) (hC : Γ ⊢[PRAAx] turnedClose C' C v (succ p))
    (h : Γ ⊢[PRAAx] innerAgreement F C (succ p)) : Γ ⊢[PRAAx] innerAgreement F' C' p := by
  unfold innerAgreement
  ipra_enter [hu] with [hv, hF, hC, h] using [subst_bounded, subst_turnedChart, subst_turnedClose,
    subst_innerAgreement, subst_radiusPoint, subst_unit]
  exact turned_close_point _ _ _ _ _ _ (var 0) hv hF hC h hu

/-! ### Suppliers of `turnedChart` -/

/-- **A dilation by `μ·v` is the dilation by `μ` read in the direction `v`.** -/
theorem dilated_turned (P d μ v : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d) :
    Γ ⊢[PRAAx] turnedChart (dilated P d (qmul μ v)) (dilated P d μ) v := by
  unfold turnedChart
  ipra_enter with [hP] using [subst_length, subst_dilated, subst_qmul]
  exact (dilation_evaluation _ _ _ (var 0) hP).eqTrans
    ((evaluate_congr (.eqRefl _) (step_turn _ _ (var 0))).eqTrans
      (dilation_evaluation _ _ _ _ hP).eqSymm)

/-- **The chart of the pole sum with the step `μ·v` is the chart with the step `μ` read in the
direction `v`** (same centre, same degree). -/
theorem polar_turned (K rb q0 r0 Ru Wu Rt Wt c μ d v : PTm n) :
    Γ ⊢[PRAAx] turnedChart (polarChart K rb q0 r0 Ru Wu Rt Wt c (qmul μ v) d)
      (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) v :=
  dilated_turned (polarGerm K rb q0 r0 Ru Wu Rt Wt c d) d μ v
    (polar_germ_length K rb q0 r0 Ru Wu Rt Wt c d)

/-- **The anchor germ with the rate `κ·v` is the anchor germ with the rate `κ` read in the
direction `v`.** -/
theorem anchor_turned (κ K v : PTm n) :
    Γ ⊢[PRAAx] turnedChart (anchorGerm (qmul κ v) K) (anchorGerm κ K) v :=
  dilated_turned (expTable K) K κ v (exp_length K)

/-- A scalar multiple of a turned chart. -/
theorem scaled_turned (H' H s v : PTm n) (h : Γ ⊢[PRAAx] turnedChart H' H v) :
    Γ ⊢[PRAAx] turnedChart (scaled H' s) (scaled H s) v := by
  unfold turnedChart
  ipra_enter with [h] using [subst_turnedChart, subst_scaled, subst_qmul]
  exact (evaluation_linearity _ _ (var 0)).eqTrans
    ((qmul_congr (.eqRefl _) (turned_at _ _ _ (var 0) h)).eqTrans (evaluation_linearity _ _ _).eqSymm)

/-- **A quadrature with the arguments `v·b_i`** is the quadrature with the arguments `b_i` read in
the direction `v`. -/
theorem buffer_turned (W a b : PTm 2) (d N x v : PTm n)
    (h : Γ ⊢[PRAAx] turnedTerms a b N x v) :
    Γ ⊢[PRAAx] turnedChart (buffer W a d N x) (buffer W b d N x) v := by
  unfold turnedChart
  ipra_enter with [h] using [subst_turnedTerms, subst_buffer]
  exact turned_evaluation W a b _ _ _ _ (var 0) h

/-- **The stage-zero chart of the window along a path with the arguments `v·b_i`** is the
quadrature `(W, b)` read in the direction `v`. -/
theorem vert_window_turned (W a b : PTm 2) (Nw Kp : PTm 1) (q x v : PTm n)
    (h : Γ ⊢[PRAAx] turnedTerms a b (inst1 Nw x) x v) :
    Γ ⊢[PRAAx] turnedChart (inst3 (vertWindow W a Nw Kp) zero q x)
      (buffer W b (inst1 Kp x) (inst1 Nw x) x) v := by
  unfold turnedChart
  ipra_enter with [h] using [subst_turnedTerms, subst_buffer]
  exact vert_window_stage_zero W a b Nw Kp _ _ _ (var 0) h

/-- **The headed table of turned charts.** -/
theorem headed_turned (G' Hp' Hm' G Hp Hm d v : PTm n)
    (hG' : Γ ⊢[PRAAx] length G' ≐ succ d) (hHp' : Γ ⊢[PRAAx] length Hp' ≐ succ d)
    (hHm' : Γ ⊢[PRAAx] length Hm' ≐ succ d)
    (hG : Γ ⊢[PRAAx] length G ≐ succ d) (hHp : Γ ⊢[PRAAx] length Hp ≐ succ d)
    (hHm : Γ ⊢[PRAAx] length Hm ≐ succ d)
    (tG : Γ ⊢[PRAAx] turnedChart G' G v) (tP : Γ ⊢[PRAAx] turnedChart Hp' Hp v)
    (tM : Γ ⊢[PRAAx] turnedChart Hm' Hm v) :
    Γ ⊢[PRAAx] turnedChart (headedTable G' Hp' Hm' d) (headedTable G Hp Hm d) v := by
  unfold turnedChart
  ipra_enter with [hG', hHp', hHm', hG, hHp, hHm, tG, tP, tM] using [subst_length, subst_turnedChart,
    subst_headedTable]
  exact (headed_evaluation _ _ _ _ (var 0) hG' hHp' hHm').eqTrans
    ((qsub_congr (turned_at _ _ _ _ tG) (qsub_congr (turned_at _ _ _ _ tP) (turned_at _ _ _ _ tM))).eqTrans
      (headed_evaluation _ _ _ _ _ hG hHp hHm).eqSymm)

/-! ### The truncated product of turned factors -/

theorem product_turned_point (F' H' F H d v p u : PTm n)
    (hF' : Γ ⊢[PRAAx] length F' ≐ succ d) (hH' : Γ ⊢[PRAAx] length H' ≐ succ d)
    (hF : Γ ⊢[PRAAx] length F ≐ succ d) (hH : Γ ⊢[PRAAx] length H ≐ succ d)
    (hv : Γ ⊢[PRAAx] bounded v one one)
    (tF : Γ ⊢[PRAAx] turnedChart F' F v) (tH : Γ ⊢[PRAAx] turnedChart H' H v)
    (close' : Γ ⊢[PRAAx] truncationClose (productTable F' H' d d) (d+d) d (succ p))
    (close : Γ ⊢[PRAAx] truncationClose (productTable F H d d) (d+d) d (succ p))
    (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (truncatedProduct F' H' d d d) (qmul (radiusPoint one (num 8)) u))
      (evaluate (truncatedProduct F H d d d) (qmul (qmul (radiusPoint one (num 8)) u) v))
      one (unit p) :=
  let hk := unit_positive (Γ := Γ) (succ p)
  let hw := inner_point_unit u hu
  distance_radius_mono _ _ (one+one) (unit (succ p)) one (unit p) hk (unit_positive p)
    (le_congr (by ipra_ring : Γ ⊢[PRAAx] two*unit p ≐ (one+one)*unit p)
      ((one_mul _).eqTrans (unit_succ p)).eqSymm (le_refl (two*unit p)))
    (distance_triangle_same _ _ _ one one (unit (succ p)) hk
      (distance_symmetric _ _ _ _ hk (close_at _ _ _ _ _ close' hw))
      (distance_congr
        ((product_table_evaluation F H d d _ hF hH).eqTrans
          ((qmul_congr (turned_at _ _ _ _ tF) (turned_at _ _ _ _ tH)).eqSymm.eqTrans
            (product_table_evaluation F' H' d d _ hF' hH').eqSymm))
        (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (close_at _ _ _ _ _ close (unit_product _ v hw hv))))

/-- **The truncated product of two turned factors against the truncated product of the factors**:
within `2^-p` on the inner disk, if the two truncations are within `2^-(p+1)` of the exact products
on the unit disk. -/
theorem product_turned_of_close (F' H' F H d v p : PTm n)
    (hF' : Γ ⊢[PRAAx] length F' ≐ succ d) (hH' : Γ ⊢[PRAAx] length H' ≐ succ d)
    (hF : Γ ⊢[PRAAx] length F ≐ succ d) (hH : Γ ⊢[PRAAx] length H ≐ succ d)
    (hv : Γ ⊢[PRAAx] bounded v one one)
    (tF : Γ ⊢[PRAAx] turnedChart F' F v) (tH : Γ ⊢[PRAAx] turnedChart H' H v)
    (close' : Γ ⊢[PRAAx] truncationClose (productTable F' H' d d) (d+d) d (succ p))
    (close : Γ ⊢[PRAAx] truncationClose (productTable F H d d) (d+d) d (succ p)) :
    Γ ⊢[PRAAx] turnedClose (truncatedProduct F' H' d d d) (truncatedProduct F H d d d) v p := by
  unfold turnedClose
  ipra_enter [hu] with [hF', hH', hF, hH, hv, tF, tH, close', close] using [subst_length, subst_bounded,
    subst_turnedChart, subst_truncationClose, ModelJoinProduct.subst_truncatedProduct,
    ChartDictionaryGerms.subst_productTable, subst_radiusPoint, subst_unit]
  exact product_turned_point _ _ _ _ _ _ _ (var 0) hF' hH' hF hH hv tF tH close' close hu

/-- **The same from the caps of the four factors** on `|ζ| ≤ R`, `2 ≤ R`, and the two truncation
guards `d·(A·A')·2^(p+1) ≤ 2^(d+1)`. -/
theorem product_turned_close (F' H' F H d v p R A1 A1' A2 A2' : PTm n)
    (hF' : Γ ⊢[PRAAx] length F' ≐ succ d) (hH' : Γ ⊢[PRAAx] length H' ≐ succ d)
    (hF : Γ ⊢[PRAAx] length F ≐ succ d) (hH : Γ ⊢[PRAAx] length H ≐ succ d)
    (hv : Γ ⊢[PRAAx] bounded v one one)
    (tF : Γ ⊢[PRAAx] turnedChart F' F v) (tH : Γ ⊢[PRAAx] turnedChart H' H v)
    (hR : Γ ⊢[PRAAx] le (two*one) R)
    (wideF' : Γ ⊢[PRAAx] diskCap F' R one A1 one) (wideH' : Γ ⊢[PRAAx] diskCap H' R one A1' one)
    (wideF : Γ ⊢[PRAAx] diskCap F R one A2 one) (wideH : Γ ⊢[PRAAx] diskCap H R one A2' one)
    (guard' : Γ ⊢[PRAAx] le (monus (d+d) d*(A1*A1')*unit (succ p)) ((one*one)*unit (succ d)))
    (guard : Γ ⊢[PRAAx] le (monus (d+d) d*(A2*A2')*unit (succ p)) ((one*one)*unit (succ d))) :
    Γ ⊢[PRAAx] turnedClose (truncatedProduct F' H' d d d) (truncatedProduct F H d d d) v p :=
  product_turned_of_close F' H' F H d v p hF' hH' hF hH hv tF tH
    (product_close F' H' d d d _ R A1 A1' one one hF' hH' (le_add_right d d) (le_refl one)
      (le_refl one) hR wideF' wideH' guard')
    (product_close F H d d d _ R A2 A2' one one hF hH (le_add_right d d) (le_refl one)
      (le_refl one) hR wideF wideH guard)

/-! ### The starting agreement of the vertical chain -/

/-- **The starting agreement of the vertical chain from the agreement of the real quadrature at the
foot.** `K = Kp(x)`, `N = Nw(x)`. The window of the vertical path has the weights `W_i(x)` and the
arguments `a_i(x) ≐ v·b_i(x)`; the model chart is the truncated product of the turned headed table
and the turned factor. -/
theorem vertical_start (W a b : PTm 2) (Nw Kp : PTm 1)
    (q x v p G Hp Hm H G' Hp' Hm' H' R Af Ah Af' Ah' : PTm n)
    (hv : Γ ⊢[PRAAx] bounded v one one)
    (turned : Γ ⊢[PRAAx] turnedTerms a b (inst1 Nw x) x v)
    -- the last stage of the real continuation, in the degree `Kp(x)`
    (real : Γ ⊢[PRAAx] innerAgreement (buffer W b (inst1 Kp x) (inst1 Nw x) x)
      (truncatedProduct (headedTable G Hp Hm (inst1 Kp x)) H (inst1 Kp x) (inst1 Kp x) (inst1 Kp x))
      (succ p))
    -- the factors of the model in the direction `v`
    (hG : Γ ⊢[PRAAx] length G ≐ succ (inst1 Kp x)) (hHp : Γ ⊢[PRAAx] length Hp ≐ succ (inst1 Kp x))
    (hHm : Γ ⊢[PRAAx] length Hm ≐ succ (inst1 Kp x)) (hH : Γ ⊢[PRAAx] length H ≐ succ (inst1 Kp x))
    (hG' : Γ ⊢[PRAAx] length G' ≐ succ (inst1 Kp x))
    (hHp' : Γ ⊢[PRAAx] length Hp' ≐ succ (inst1 Kp x))
    (hHm' : Γ ⊢[PRAAx] length Hm' ≐ succ (inst1 Kp x))
    (hH' : Γ ⊢[PRAAx] length H' ≐ succ (inst1 Kp x))
    (tG : Γ ⊢[PRAAx] turnedChart G' G v) (tP : Γ ⊢[PRAAx] turnedChart Hp' Hp v)
    (tM : Γ ⊢[PRAAx] turnedChart Hm' Hm v) (tH : Γ ⊢[PRAAx] turnedChart H' H v)
    -- the truncations
    (hR : Γ ⊢[PRAAx] le (two*one) R)
    (wideF' : Γ ⊢[PRAAx] diskCap (headedTable G' Hp' Hm' (inst1 Kp x)) R one Af' one)
    (wideH' : Γ ⊢[PRAAx] diskCap H' R one Ah' one)
    (wideF : Γ ⊢[PRAAx] diskCap (headedTable G Hp Hm (inst1 Kp x)) R one Af one)
    (wideH : Γ ⊢[PRAAx] diskCap H R one Ah one)
    (guard' : Γ ⊢[PRAAx] le (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*(Af'*Ah')*unit (succ (succ p)))
      ((one*one)*unit (succ (inst1 Kp x))))
    (guard : Γ ⊢[PRAAx] le (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*(Af*Ah)*unit (succ (succ p)))
      ((one*one)*unit (succ (inst1 Kp x)))) :
    Γ ⊢[PRAAx] innerAgreement (inst3 (vertWindow W a Nw Kp) zero q x)
      (truncatedProduct (headedTable G' Hp' Hm' (inst1 Kp x)) H' (inst1 Kp x) (inst1 Kp x)
        (inst1 Kp x)) p :=
  turned_inner_close _ _ _ _ v p hv (vert_window_turned W a b Nw Kp q x v turned)
    (product_turned_close _ H' _ H (inst1 Kp x) v (succ p) R Af' Ah' Af Ah
      (headed_length _ _ _ _) hH' (headed_length _ _ _ _) hH hv
      (headed_turned G' Hp' Hm' G Hp Hm (inst1 Kp x) v hG' hHp' hHm' hG hHp hHm tG tP tM) tH hR
      wideF' wideH' wideF wideH guard' guard)
    real

#print axioms turned_inner
#print axioms turned_inner_close
#print axioms dilated_turned
#print axioms polar_turned
#print axioms anchor_turned
#print axioms buffer_turned
#print axioms vert_window_turned
#print axioms headed_turned
#print axioms product_turned_close
#print axioms vertical_start

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalAgreementTurn

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootJoinHalfStart

/-!
# The headed model at the foot in two degrees: the change of degree reduced to the factors

Notation of `FootJoinStart` and `FootJoinHalf`: `footProduct … d x` is the truncated product of the
headed table `Φ_d = G_d − Hp_d + Hm_d` and the factor `H_d` in the degree `d`
(`G_d` the chart of the pole sum, `Hp_d`, `Hm_d` the two halves of the head, `H_d` the scaled
anchor germ); `halfAgreement F C p` is `|F(u/16) − C(u/16)| ≤ 2^-p` for `|u| ≤ 1`.

## Results (arbitrary terms, arbitrary context)

* `headed_distance`: `|(g − (p − m)) − (g' − (p' − m'))| ≤ 2^-e` from `|g − g'| ≤ 2^-(e+1)` and
  `|p − p'|, |m − m'| ≤ 2^-(e+2)`;
* `headed_half_close`: the headed tables of two triples (of two degrees) agree on the half of the
  inner disk within `2^-e` if the first entries agree within `2^-(e+1)` and the two halves within
  `2^-(e+2)`;
* `product_half_close`: **the truncated products `T_{d₁}(F₁·H₁)` and `T_{d₂}(F₂·H₂)` agree on the
  half of the inner disk within `2^-e`** if `|F₁|, |H₂| ≤ B` on the unit disk, `2B ≤ 2^k`, the
  factors agree on the half of the inner disk within `2^-(e+1+k)`, and each truncation is within
  `2^-(e+2)` of the exact product on the unit disk (`AnchorGermTruncation.truncationClose`, supplied
  by `AnchorGermProduct.product_close` from caps on `|ζ| ≤ 2`);
* `foot_product_half_close`: **the hypothesis `closeQ` of
  `FootJoinHalfStart.vertical_start_half`** (`halfAgreement` of the foot products of the degrees
  `d` and `K ≤ d`, at the precision `e`) from: the two charts of the pole sum within
  `2^-(e+2+k)`; for each half of the head a cap `A/B` of its polynomial of the degree `d` on the
  inner disk and the guard `(d ∸ K)·A·2^(e+3+k) ≤ B·2^(K+1)`
  (`FootJoinHalf.buffer_half_down`); the two scaled anchor germs within `2^-(e+1+k)`; the caps
  `B` and the two truncations.

Not proved here (named hypotheses of `foot_product_half_close`): `K ≤ d`; `closeG` (the charts of
the pole sum of the degrees `d` and `K` at the same centre: both are within the error of
`PoleSumChart.polar_chart_error` of the pole sum itself, the composition is not written);
`closeH` (the scaled anchor germs of the degrees `d` and `K`: `AnchorGermTable.anchor_truncation`
times the scalar, not written); the caps of the halves on the inner disk and their guards; the caps
`capF`, `capH` on the unit disk, `2B ≤ 2^k`; the two truncations `truncD`, `truncK`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootJoinModel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length)
open SignedGammaWindowSelection.Grid (scalarAt)
open FinitePolePilotChain (diskCap subst_diskCap disk_cap_at)
open ChartDictionaryGerms (productTable subst_productTable product_table_evaluation sum_distance
  product_distance)
open AnchorGermTable (anchorGerm)
open AnchorGermTruncation (truncationClose subst_truncationClose close_at three_step)
open AnchorGermProduct (truncatedProduct)
open ModelJoinProduct (subst_truncatedProduct)
open PoleSumChart (polarChart polar_chart_length)
open PoleSumAnchor (anchor_scaled_length)
open HeadGermFactor (headedTable subst_headedTable headed_evaluation headed_length)
open VerticalAgreementTurn (unit_product)
open FootJoinRestage (restage)
open FootJoinStart (footProduct)
open FootJoinHalf (halfAgreement subst_halfAgreement half_at half_symm innerCap buffer_half_down)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `|u/16| ≤ 1` for `|u| ≤ 1`. -/
theorem half_point_unit (u : PTm n) (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint one (num 16)) u) one one :=
  unit_product _ u
    (bounded_radius_mono _ one (num 16) one one (by ipra_pos) (le_refl one) (by ipra_le!)
      (radius_bounded one (num 16) (by ipra_pos))) hu

/-! ### The headed table -/

/-- The distance of two values `g − (p − m)`. -/
theorem headed_distance (g p m g' p' m' e : PTm n)
    (dG : Γ ⊢[PRAAx] distanceBounded g g' one (unit (succ e)))
    (dP : Γ ⊢[PRAAx] distanceBounded p p' one (unit (succ (succ e))))
    (dM : Γ ⊢[PRAAx] distanceBounded m m' one (unit (succ (succ e)))) :
    Γ ⊢[PRAAx] distanceBounded (qsub g (qsub p m)) (qsub g' (qsub p' m')) one (unit e) := by
  have dN : Γ ⊢[PRAAx] distanceBounded (qnegative p) (qnegative p') one (unit (succ (succ e))) :=
    bound_congr (by ipra_gauss_eq : Γ ⊢[PRAAx] qsub p' p ≐ qsub (qnegative p) (qnegative p'))
      (.eqRefl _) (.eqRefl _) (distance_symmetric _ _ _ _ (unit_positive _) dP)
  exact distance_congr
    (by ipra_gauss_eq : Γ ⊢[PRAAx] qadd g (qadd m (qnegative p)) ≐ qsub g (qsub p m))
    (by ipra_gauss_eq : Γ ⊢[PRAAx] qadd g' (qadd m' (qnegative p')) ≐ qsub g' (qsub p' m'))
    (.eqRefl _) (.eqRefl _)
    (sum_distance _ _ _ _ e dG (sum_distance _ _ _ _ (succ e) dM dN))

/-- **The headed tables of two triples agree on the half of the inner disk.** -/
theorem headed_half_close (G₁ P₁ M₁ d₁ G₂ P₂ M₂ d₂ e : PTm n)
    (hG₁ : Γ ⊢[PRAAx] length G₁ ≐ succ d₁) (hP₁ : Γ ⊢[PRAAx] length P₁ ≐ succ d₁)
    (hM₁ : Γ ⊢[PRAAx] length M₁ ≐ succ d₁)
    (hG₂ : Γ ⊢[PRAAx] length G₂ ≐ succ d₂) (hP₂ : Γ ⊢[PRAAx] length P₂ ≐ succ d₂)
    (hM₂ : Γ ⊢[PRAAx] length M₂ ≐ succ d₂)
    (cG : Γ ⊢[PRAAx] halfAgreement G₁ G₂ (succ e))
    (cP : Γ ⊢[PRAAx] halfAgreement P₁ P₂ (succ (succ e)))
    (cM : Γ ⊢[PRAAx] halfAgreement M₁ M₂ (succ (succ e))) :
    Γ ⊢[PRAAx] halfAgreement (headedTable G₁ P₁ M₁ d₁) (headedTable G₂ P₂ M₂ d₂) e := by
  unfold halfAgreement
  ipra_enter [hu] with [hG₁, hP₁, hM₁, hG₂, hP₂, hM₂, cG, cP, cM] using [subst_bounded, subst_length,
    subst_halfAgreement, subst_headedTable, subst_radiusPoint, subst_unit]
  exact distance_congr (headed_evaluation _ _ _ _ _ hG₁ hP₁ hM₁).eqSymm
    (headed_evaluation _ _ _ _ _ hG₂ hP₂ hM₂).eqSymm (.eqRefl _) (.eqRefl _)
    (headed_distance _ _ _ _ _ _ _ (half_at _ _ _ (var 0) cG hu) (half_at _ _ _ (var 0) cP hu)
      (half_at _ _ _ (var 0) cM hu))

/-! ### The truncated product -/

theorem product_half_point (F₁ H₁ d₁ F₂ H₂ d₂ B k e u : PTm n)
    (hF₁ : Γ ⊢[PRAAx] length F₁ ≐ succ d₁) (hH₁ : Γ ⊢[PRAAx] length H₁ ≐ succ d₁)
    (hF₂ : Γ ⊢[PRAAx] length F₂ ≐ succ d₂) (hH₂ : Γ ⊢[PRAAx] length H₂ ≐ succ d₂)
    (capF : Γ ⊢[PRAAx] diskCap F₁ one one B one) (capH : Γ ⊢[PRAAx] diskCap H₂ one one B one)
    (hB : Γ ⊢[PRAAx] le (two*B) (unit k))
    (cF : Γ ⊢[PRAAx] halfAgreement F₁ F₂ (succ e+k))
    (cH : Γ ⊢[PRAAx] halfAgreement H₁ H₂ (succ e+k))
    (t₁ : Γ ⊢[PRAAx] truncationClose (productTable F₁ H₁ d₁ d₁) (d₁+d₁) d₁ (succ (succ e)))
    (t₂ : Γ ⊢[PRAAx] truncationClose (productTable F₂ H₂ d₂ d₂) (d₂+d₂) d₂ (succ (succ e)))
    (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (truncatedProduct F₁ H₁ d₁ d₁ d₁) (qmul (radiusPoint one (num 16)) u))
      (evaluate (truncatedProduct F₂ H₂ d₂ d₂ d₂) (qmul (radiusPoint one (num 16)) u))
      one (unit e) :=
  let w := qmul (radiusPoint one (num 16)) u
  let hw : Γ ⊢[PRAAx] bounded w one one := half_point_unit u hu
  three_step _ (qmul (evaluate F₁ w) (evaluate H₁ w)) (qmul (evaluate F₂ w) (evaluate H₂ w)) _ e
    (distance_symmetric _ _ _ _ (unit_positive _)
      (distance_congr (product_table_evaluation F₁ H₁ d₁ d₁ w hF₁ hH₁) (.eqRefl _) (.eqRefl _)
        (.eqRefl _) (close_at _ _ _ _ w t₁ hw)))
    (product_distance _ _ _ _ B k (succ e) (disk_cap_at _ _ _ _ _ w capF hw)
      (disk_cap_at _ _ _ _ _ w capH hw) hB (half_at _ _ _ u cF hu) (half_at _ _ _ u cH hu))
    (distance_congr (product_table_evaluation F₂ H₂ d₂ d₂ w hF₂ hH₂) (.eqRefl _) (.eqRefl _)
      (.eqRefl _) (close_at _ _ _ _ w t₂ hw))

/-- **The truncated products of two pairs of factors (of two degrees) agree on the half of the
inner disk.** -/
theorem product_half_close (F₁ H₁ d₁ F₂ H₂ d₂ B k e : PTm n)
    (hF₁ : Γ ⊢[PRAAx] length F₁ ≐ succ d₁) (hH₁ : Γ ⊢[PRAAx] length H₁ ≐ succ d₁)
    (hF₂ : Γ ⊢[PRAAx] length F₂ ≐ succ d₂) (hH₂ : Γ ⊢[PRAAx] length H₂ ≐ succ d₂)
    (capF : Γ ⊢[PRAAx] diskCap F₁ one one B one) (capH : Γ ⊢[PRAAx] diskCap H₂ one one B one)
    (hB : Γ ⊢[PRAAx] le (two*B) (unit k))
    (cF : Γ ⊢[PRAAx] halfAgreement F₁ F₂ (succ e+k))
    (cH : Γ ⊢[PRAAx] halfAgreement H₁ H₂ (succ e+k))
    (t₁ : Γ ⊢[PRAAx] truncationClose (productTable F₁ H₁ d₁ d₁) (d₁+d₁) d₁ (succ (succ e)))
    (t₂ : Γ ⊢[PRAAx] truncationClose (productTable F₂ H₂ d₂ d₂) (d₂+d₂) d₂ (succ (succ e))) :
    Γ ⊢[PRAAx] halfAgreement (truncatedProduct F₁ H₁ d₁ d₁ d₁) (truncatedProduct F₂ H₂ d₂ d₂ d₂) e := by
  unfold halfAgreement
  ipra_enter [hu] with [hF₁, hH₁, hF₂, hH₂, capF, capH, hB, cF, cH, t₁, t₂] using [subst_bounded,
    subst_length, subst_diskCap, subst_halfAgreement, subst_truncationClose, subst_productTable,
    subst_truncatedProduct, subst_radiusPoint, subst_unit]
  exact product_half_point _ _ _ _ _ _ _ _ _ (var 0) hF₁ hH₁ hF₂ hH₂ capF capH hB cF cH t₁ t₂ hu

/-! ### The foot product in two degrees -/

/-- **The change of degree of the model at the foot, on the half of the inner disk, from the
changes of degree of its factors.** `d` is the higher degree, `Kd ≤ d` the lower one. -/
theorem foot_product_half_close (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2)
    (lamr : PTm 3) (wp bp wm bm : PTm 2) (Nh T P : PTm 1)
    (d Kd x e k B Ap Bp Am Bm : PTm n)
    (hK : Γ ⊢[PRAAx] le Kd d)
    -- the chart of the pole sum
    (closeG : Γ ⊢[PRAAx] halfAgreement
      (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
        (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) d)
      (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
        (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) Kd)
      (succ (succ e+k)))
    -- the two halves of the head
    (hBp : Γ ⊢[PRAAx] le one Bp)
    (capP : Γ ⊢[PRAAx] innerCap (buffer (restage T wp) (restage T bp) d (inst1 Nh x) x) Ap Bp)
    (guardP : Γ ⊢[PRAAx] le (monus d Kd*Ap*unit (succ (succ (succ e+k)))) (Bp*unit (succ Kd)))
    (hBm : Γ ⊢[PRAAx] le one Bm)
    (capM : Γ ⊢[PRAAx] innerCap (buffer (restage T wm) (restage T bm) d (inst1 Nh x) x) Am Bm)
    (guardM : Γ ⊢[PRAAx] le (monus d Kd*Am*unit (succ (succ (succ e+k)))) (Bm*unit (succ Kd)))
    -- the anchor factor
    (closeH : Γ ⊢[PRAAx] halfAgreement
      (scaled (anchorGerm (inst1 κr x) d) (inst3 lamr (scalarAt T x) (scalarAt P x) x))
      (scaled (anchorGerm (inst1 κr x) Kd) (inst3 lamr (scalarAt T x) (scalarAt P x) x))
      (succ e+k))
    -- the caps on the unit disk
    (capF : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) d)
        (buffer (restage T wp) (restage T bp) d (inst1 Nh x) x)
        (buffer (restage T wm) (restage T bm) d (inst1 Nh x) x) d) one one B one)
    (capH : Γ ⊢[PRAAx] diskCap
      (scaled (anchorGerm (inst1 κr x) Kd) (inst3 lamr (scalarAt T x) (scalarAt P x) x))
      one one B one)
    (hB : Γ ⊢[PRAAx] le (two*B) (unit k))
    -- the two truncations
    (truncD : Γ ⊢[PRAAx] truncationClose
      (productTable
        (headedTable
          (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
            (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) d)
          (buffer (restage T wp) (restage T bp) d (inst1 Nh x) x)
          (buffer (restage T wm) (restage T bm) d (inst1 Nh x) x) d)
        (scaled (anchorGerm (inst1 κr x) d) (inst3 lamr (scalarAt T x) (scalarAt P x) x)) d d)
      (d+d) d (succ (succ e)))
    (truncK : Γ ⊢[PRAAx] truncationClose
      (productTable
        (headedTable
          (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
            (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) Kd)
          (buffer (restage T wp) (restage T bp) Kd (inst1 Nh x) x)
          (buffer (restage T wm) (restage T bm) Kd (inst1 Nh x) x) Kd)
        (scaled (anchorGerm (inst1 κr x) Kd) (inst3 lamr (scalarAt T x) (scalarAt P x) x)) Kd Kd)
      (Kd+Kd) Kd (succ (succ e))) :
    Γ ⊢[PRAAx] halfAgreement
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P d x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P Kd x) e :=
  product_half_close _ _ d _ _ Kd B k e (headed_length _ _ _ _) (anchor_scaled_length _ _ _)
    (headed_length _ _ _ _) (anchor_scaled_length _ _ _) capF capH hB
    (headed_half_close _ _ _ d _ _ _ Kd (succ e+k) (polar_chart_length _ _ _ _ _ _ _ _ _ _ _)
      (buffer_length _ _ _ _ _) (buffer_length _ _ _ _ _)
      (polar_chart_length _ _ _ _ _ _ _ _ _ _ _) (buffer_length _ _ _ _ _)
      (buffer_length _ _ _ _ _) closeG
      (half_symm _ _ _
        (buffer_half_down (restage T wp) (restage T bp) d Kd (inst1 Nh x) x Ap Bp _ hK hBp capP
          guardP))
      (half_symm _ _ _
        (buffer_half_down (restage T wm) (restage T bm) d Kd (inst1 Nh x) x Am Bm _ hK hBm capM
          guardM)))
    closeH truncD truncK

#print axioms headed_half_close
#print axioms product_half_close
#print axioms foot_product_half_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootJoinModel

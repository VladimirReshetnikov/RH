import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadGermAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StartOverlapLinks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadGermPoint

/-!
# The starting overlap of the headed model: the true starting agreement

`StartOverlapLinks` (section 1): the window of the continuation starts at the node `y = L + 1 ≥ 2`,
so the Taylor polynomial of the stage-zero window is a germ of `2^(−ν)·2^(rs)·(Ψ − Hd_L − Tl)`, and
the hypothesis `overlap` of the endpoints of the product program `Ψ·(anchor)` needs the link `head`
(`|Av·Hd| ≤ ε₇/D`), which no identity of the reference proof supplies.

For the headed model program of `HeadGermStage` the germ of the stage one is the truncated product
of `F₁ = G₁ − Hp₁ + Hm₁` (`G₁` the chart of the pole sum at the centre of the stage one, `Hp₁`, `Hm₁`
the two halves of the head at the datum `(1,x)`) and the factor germ `H₁`. At a point `v` of the
unit disk, `ζ₁ = v/8`:

  `F₁(ζ₁) = G₁(ζ₁) − hd`,   `hd = Hp₁(ζ₁) − Hm₁(ζ₁)`   (`HeadGermFactor.headed_evaluation`, exact),

and with the links

  `|F₁(ζ₁)·H₁(ζ₁) − Mdl| ≤ ε₁/D` (`model`),  `|G₁(ζ₁) − Ψv| ≤ ε₂/D` (`chart`),
  `|H₁(ζ₁) − Av| ≤ ε₃/D` (`anchor`),  `|Ψv − S| ≤ ε₄/D` (`far`),  `|S − (Tr + Hd)| ≤ ε₅/D` (`cut`),
  `|Av·Tr − W| ≤ ε₆/D` (`window`),  `|hd − Hd| ≤ ε₈/D` (`headLink`)

one has `F₁(ζ₁) ≈ Ψv − Hd ≈ Tr` and `Mdl ≈ Av·Tr ≈ W`:

* `HeadGermPoint.headed_point_overlap`: `|Mdl − W| ≤ 2^-k` if
  `(ε₁ + BF·ε₃ + BA·(ε₂ + ε₄ + ε₅ + ε₈) + ε₆)·2^k ≤ D`. It is
  `StartOverlapPoint.start_point_overlap` with the first factor `F₁(ζ₁)`, the transform `Tr` in the
  place of the whole-range side and the head `0`: **the smallness link `head` is gone**; in its
  place stands `headLink`, the value of the germ of the head against the head `Hd` of the cut.
* `headed_polar_point`: the same at the point `v/8`, with `model` discharged by
  `AnchorGermProduct.product_tail` (caps of `F₁` and `H₁` on `|ζ| ≤ R`, `R ≥ 2`) and `chart` by
  `PoleSumChart.polar_chart_error`;
* `headed_stage_one_overlap`: `chartOverlap (truncatedProduct F₁ H₁ d d d) Old k` for arbitrary
  terms, from the links at the generic point of the disk (`StartOverlapStage.diskContext`);
* `headed_anchored_start_overlap`: **the hypothesis `overlap` of
  `HeadGermAgreement.headed_pole_sum_agreement`, verbatim** (the final `example` feeds it).

Not proved here (the complete list of hypotheses of `headed_anchored_start_overlap`):
(existing suppliers) `he`, `hF`, `hJ`, `hV`, `apart`, `bnd`, `hμ`, `reachJ`, `hH`, `hR`; `capF`
(`HeadGermFactor.headed_cap` from `PoleSumStage.polar_radius_cap` and `HeadGermHalf.half_cap`), `capH`;
`hD` and the payments `payChart`, `payModel`, `pay`; `bA`;
(links at the generic point of the disk) `anchor`, `far`, `cut`, `window`: as in
`StartOverlapLinks`, section 2, unchanged; `headLink`: the Taylor polynomials of the two halves of
the head at `v/8` against the value `Hd` of the head that `cut` subtracts. For the head of
`HeadGermNodes` this is the node-first form (`FinitePolePilotTail.buffer_as_nodes`, exact) and the
comparison of each kernel times the truncated exponential with the Mellin power of the node: the
link (a2) of `StartOverlapLinks` on the nodes `b ≤ n < b(L+1)`, with the anchor `b` (`r = 0`).
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadGermStart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono
  distance_triangle_same)
open GaussianRationalHorner (evaluate positive_product qadd qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qsub subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowProgram)
open FinitePolePilotChain (diskCap disk_cap_at subst_diskCap)
open FinitePolePilotTransfer (chartOverlap)
open ChartRecentringGuard (constantCap)
open ContinuationAssembly (contDemand)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeStageOne)
open AnchorGermProduct (truncatedProduct product_tail)
open ModelJoinProduct (subst_truncatedProduct)
open PoleSumAlgebra (polarModel)
open PoleSumChart (polarApart polarBounds polarRadius polarChart subst_polarApart subst_polarBounds
  subst_polarChart polar_chart_length polar_chart_error)
open StartOverlapPoint (start_point_overlap)
open StartOverlapModel (inner_point)
open StartOverlapStage (diskContext newPoint oldPoint)
open StartOverlapLinks (oneDegree zeroWindow oneModel)
open HeadGermFactor (headedTable subst_headedTable headed_length headed_evaluation)
open HeadGermPoint (headed_point_overlap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The point `v/8` of the stage-one chart -/

/-- **The starting overlap at the point `v/8`** for the truncated product of
`(chart of the pole sum) − Hp + Hm` and a factor germ `H`, with the model side discharged. -/
theorem headed_polar_point
    (K rb q0 r0 Ru Wu Rt Wt c μ d Hp Hm H W k e F M J U V R Af Ah ε₁ ε₂ ε₃ ε₄ ε₅ ε₆ ε₈ BA D v Av S Tr Hd :
      PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hV : Γ ⊢[PRAAx] le one V)
    (apart : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (reachJ : Γ ⊢[PRAAx] le (U*one*(J*F)) (e*(V*num 8)))
    (hHp : Γ ⊢[PRAAx] length Hp ≐ succ d) (hHm : Γ ⊢[PRAAx] length Hm ≐ succ d)
    (hH : Γ ⊢[PRAAx] length H ≐ succ d) (hR : Γ ⊢[PRAAx] le (two*one) R)
    (capF : Γ ⊢[PRAAx] diskCap (headedTable (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) Hp Hm d) R one Af one)
    (capH : Γ ⊢[PRAAx] diskCap H R one Ah one)
    (hD : Γ ⊢[PRAAx] le one D)
    (payChart : Γ ⊢[PRAAx] le (polarRadius Ru Rt F M*D) (ε₂*(e*pw J (succ d))))
    (payModel : Γ ⊢[PRAAx] le (monus (d+d) d*(Af*Ah)*D) (ε₁*((one*one)*unit (succ d))))
    (pay : Γ ⊢[PRAAx] le ((ε₁+Af*ε₃+BA*(ε₂+ε₄+ε₅+ε₈)+ε₆)*unit k) (one*D))
    (hv : Γ ⊢[PRAAx] bounded v one one)
    (bA : Γ ⊢[PRAAx] bounded Av BA one)
    (anchor : Γ ⊢[PRAAx] distanceBounded (evaluate H (qmul (radiusPoint one (num 8)) v)) Av ε₃ D)
    (far : Γ ⊢[PRAAx] distanceBounded
      (polarModel K rb q0 r0 Ru Wu Rt Wt (qadd c (qmul μ (qmul (radiusPoint one (num 8)) v)))) S ε₄ D)
    (cut : Γ ⊢[PRAAx] distanceBounded S (qadd Tr Hd) ε₅ D)
    (window : Γ ⊢[PRAAx] distanceBounded (qmul Av Tr) W ε₆ D)
    (headLink : Γ ⊢[PRAAx] distanceBounded
      (qsub (evaluate Hp (qmul (radiusPoint one (num 8)) v)) (evaluate Hm (qmul (radiusPoint one (num 8)) v)))
      Hd ε₈ D) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (truncatedProduct (headedTable (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) Hp Hm d) H d d d)
        (qmul (radiusPoint one (num 8)) v)) W one (unit k) := by
  have h8 : Γ ⊢[PRAAx] le one (num 8 : PTm n) := le_of_eq_add (d := num 7) (by ipra_ring)
  have hw := inner_point v hv
  have hw1 : Γ ⊢[PRAAx] bounded (qmul (radiusPoint one (num 8)) v) one one :=
    bounded_radius_mono _ one (num 8) one one h8 (le_refl one) (le_of_eq_add (d := num 7) (by ipra_ring)) hw
  have h12 : Γ ⊢[PRAAx] le (one*one) (two*one : PTm n) := le_of_eq_add (d := one) (by ipra_ring)
  have hwR : Γ ⊢[PRAAx] bounded (qmul (radiusPoint one (num 8)) v) R one :=
    bounded_radius_mono _ one one R one (le_refl one) (le_refl one)
      (le_congr (.eqRefl _) (Common.mul_one_right R).eqSymm (le_trans h12 hR)) hw1
  have hG := polar_chart_length (Γ := Γ) K rb q0 r0 Ru Wu Rt Wt c μ d
  have hFl := headed_length (Γ := Γ) (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) Hp Hm d
  have bF := disk_cap_at _ R one Af one _ capF hwR
  have hB : Γ ⊢[PRAAx] le one (e*pw J (succ d)) :=
    positive_product _ _ he
      (GaussianPolynomialPerturbation.power_positive J (succ d) (le_trans Common.one_le_two hJ))
  have hDt : Γ ⊢[PRAAx] le one ((one*one)*unit (succ d)) :=
    positive_product _ _ (positive_product _ _ (le_refl one) (le_refl one)) (unit_positive (succ d))
  have chart0 := polar_chart_error K rb q0 r0 Ru Wu Rt Wt c μ d e F M J U V one (num 8) _ he hF hJ hV h8
    apart bnd hμ reachJ hw
  have chart := distance_radius_mono _ _ _ _ ε₂ D hB hD payChart (distance_symmetric _ _ _ _ hB chart0)
  have tail := product_tail (headedTable (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) Hp Hm d) H d d d
    (qmul (radiusPoint one (num 8)) v) one R Af Ah one one hFl hH (le_add_right d d) (le_refl one)
    (le_refl one) (le_refl one) hR capF capH hw1
  have model := distance_radius_mono _ _ _ _ ε₁ D hDt hD payModel tail
  exact headed_point_overlap _ _ _ _ _ _ Av S Tr Hd W ε₁ ε₂ ε₃ ε₄ ε₅ ε₆ ε₈ Af BA D k hD bF bA model
    (headed_evaluation _ Hp Hm d _ hG hHp hHm) chart anchor far cut window headLink pay

/-! ### The disk -/

/-- **The starting overlap of the headed product against a polynomial `Old`**, from the links at the
generic point of the disk. -/
theorem headed_stage_one_overlap
    (K rb q0 r0 Ru Wu Rt Wt c μ d Hp Hm H Old k e F M J U V R Af Ah ε₁ ε₂ ε₃ ε₄ ε₅ ε₆ ε₈ BA D : PTm n)
    (Av S Tr Hd : PTm (n+1))
    -- the model side (existing suppliers)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hV : Γ ⊢[PRAAx] le one V)
    (apart : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (reachJ : Γ ⊢[PRAAx] le (U*one*(J*F)) (e*(V*num 8)))
    (hHp : Γ ⊢[PRAAx] length Hp ≐ succ d) (hHm : Γ ⊢[PRAAx] length Hm ≐ succ d)
    (hH : Γ ⊢[PRAAx] length H ≐ succ d) (hR : Γ ⊢[PRAAx] le (two*one) R)
    (capF : Γ ⊢[PRAAx] diskCap (headedTable (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) Hp Hm d) R one Af one)
    (capH : Γ ⊢[PRAAx] diskCap H R one Ah one)
    -- the common denominator and the payments
    (hD : Γ ⊢[PRAAx] le one D)
    (payChart : Γ ⊢[PRAAx] le (polarRadius Ru Rt F M*D) (ε₂*(e*pw J (succ d))))
    (payModel : Γ ⊢[PRAAx] le (monus (d+d) d*(Af*Ah)*D) (ε₁*((one*one)*unit (succ d))))
    (pay : Γ ⊢[PRAAx] le ((ε₁+Af*ε₃+BA*(ε₂+ε₄+ε₅+ε₈)+ε₆)*unit k) (one*D))
    -- the cap and the links at the generic point
    (bA : diskContext Γ ⊢[PRAAx] bounded Av (Syn.shift BA) one)
    (anchor : diskContext Γ ⊢[PRAAx] distanceBounded (evaluate (Syn.shift H) newPoint) Av
      (Syn.shift ε₃) (Syn.shift D))
    (far : diskContext Γ ⊢[PRAAx] distanceBounded
      (polarModel (Syn.shift K) (Syn.shift rb) (Syn.shift q0) (Syn.shift r0) (Syn.shift Ru) (Syn.shift Wu)
        (Syn.shift Rt) (Syn.shift Wt) (qadd (Syn.shift c) (qmul (Syn.shift μ) newPoint)))
      S (Syn.shift ε₄) (Syn.shift D))
    (cut : diskContext Γ ⊢[PRAAx] distanceBounded S (qadd Tr Hd) (Syn.shift ε₅) (Syn.shift D))
    (window : diskContext Γ ⊢[PRAAx] distanceBounded (qmul Av Tr) (evaluate (Syn.shift Old) oldPoint)
      (Syn.shift ε₆) (Syn.shift D))
    (headLink : diskContext Γ ⊢[PRAAx] distanceBounded
      (qsub (evaluate (Syn.shift Hp) newPoint) (evaluate (Syn.shift Hm) newPoint)) Hd
      (Syn.shift ε₈) (Syn.shift D)) :
    Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct (headedTable (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) Hp Hm d) H d d d) Old k := by
  unfold chartOverlap
  ipra_enter [hv] with [he, hF, hJ, hV, apart, bnd, hμ, reachJ, hHp, hHm, hH, hR, capF, capH, hD,
      payChart, payModel, pay]
    using [subst_polarApart, subst_polarBounds, subst_bounded, subst_length, subst_diskCap,
      subst_polarChart, subst_headedTable, subst_truncatedProduct, subst_radiusPoint, subst_unit,
      PTm.subst_num]
  exact headed_polar_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) Av S Tr Hd
    he hF hJ hV apart bnd hμ reachJ hHp hHm hH hR capF capH hD payChart payModel pay hv bA anchor far cut
    window headLink

/-! ### The continuation -/

/-- **The hypothesis `overlap` of `HeadGermAgreement.headed_pole_sum_agreement`**, from the links at
the generic point of the stage-one disk. `Av`: the anchor value; `S`: the window side over the whole
range; `Tr`: the transform over the nodes of the window; `Hd`: the head of the cut. -/
theorem headed_anchored_start_overlap (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (wp ap wm am : PTm 2) (Nh : PTm 1) (H : PTm 3)
    (x e F Mw J U V R Af Ah ε₁ ε₂ ε₃ ε₄ ε₅ ε₆ ε₈ BA D : PTm n) (Av S Tr Hd : PTm (n+1))
    -- the model side (existing suppliers)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hV : Γ ⊢[PRAAx] le one V)
    (apart : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr (succ zero) x) e F)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) Mw)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V) (reachJ : Γ ⊢[PRAAx] le (U*one*(J*F)) (e*(V*num 8)))
    (hH : Γ ⊢[PRAAx] length (inst3 H (succ zero) (nodeStageOne g c T P x) x) ≐ succ (oneDegree g c T P x))
    (hR : Γ ⊢[PRAAx] le (two*one) R)
    (capF : Γ ⊢[PRAAx] diskCap
      (headedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctr (succ zero) x) (inst1 μ x) (oneDegree g c T P x))
        (buffer wp ap (oneDegree g c T P x) (inst1 Nh x) (pairT (succ zero) x))
        (buffer wm am (oneDegree g c T P x) (inst1 Nh x) (pairT (succ zero) x))
        (oneDegree g c T P x))
      R one Af one)
    (capH : Γ ⊢[PRAAx] diskCap (inst3 H (succ zero) (nodeStageOne g c T P x) x) R one Ah one)
    -- the common denominator and the payments
    (hD : Γ ⊢[PRAAx] le one D)
    (payChart : Γ ⊢[PRAAx] le (polarRadius (inst1 Ru x) (inst1 Rt x) F Mw*D)
      (ε₂*(e*pw J (succ (oneDegree g c T P x)))))
    (payModel : Γ ⊢[PRAAx] le
      (monus (oneDegree g c T P x+oneDegree g c T P x) (oneDegree g c T P x)*(Af*Ah)*D)
      (ε₁*((one*one)*unit (succ (oneDegree g c T P x)))))
    (pay : Γ ⊢[PRAAx] le ((ε₁+Af*ε₃+BA*(ε₂+ε₄+ε₅+ε₈)+ε₆)*unit (nodeStageOne g c T P x+two)) (one*D))
    -- the cap and the links at the generic point of the disk
    (bA : diskContext Γ ⊢[PRAAx] bounded Av (Syn.shift BA) one)
    (anchor : diskContext Γ ⊢[PRAAx] distanceBounded
      (evaluate (Syn.shift (inst3 H (succ zero) (nodeStageOne g c T P x) x)) newPoint) Av
      (Syn.shift ε₃) (Syn.shift D))
    (far : diskContext Γ ⊢[PRAAx] distanceBounded (oneModel K rb q0 r0 Ru Wu Rt Wt μ ctr x) S
      (Syn.shift ε₄) (Syn.shift D))
    (cut : diskContext Γ ⊢[PRAAx] distanceBounded S (qadd Tr Hd) (Syn.shift ε₅) (Syn.shift D))
    (window : diskContext Γ ⊢[PRAAx] distanceBounded (qmul Av Tr)
      (evaluate (Syn.shift (zeroWindow g s₀ c T P x)) oldPoint) (Syn.shift ε₆) (Syn.shift D))
    (headLink : diskContext Γ ⊢[PRAAx] distanceBounded
      (qsub
        (evaluate (Syn.shift (buffer wp ap (oneDegree g c T P x) (inst1 Nh x) (pairT (succ zero) x))) newPoint)
        (evaluate (Syn.shift (buffer wm am (oneDegree g c T P x) (inst1 Nh x) (pairT (succ zero) x))) newPoint))
      Hd (Syn.shift ε₈) (Syn.shift D)) :
    Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable
          (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
            (inst1 Rt x) (inst1 Wt x) (inst2 ctr (succ zero) x) (inst1 μ x)
            (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
          (buffer wp ap (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 Nh x)
            (pairT (succ zero) x))
          (buffer wm am (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 Nh x)
            (pairT (succ zero) x))
          (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
        (inst3 H (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two) :=
  headed_stage_one_overlap (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
    (inst1 Rt x) (inst1 Wt x) (inst2 ctr (succ zero) x) (inst1 μ x) (oneDegree g c T P x)
    (buffer wp ap (oneDegree g c T P x) (inst1 Nh x) (pairT (succ zero) x))
    (buffer wm am (oneDegree g c T P x) (inst1 Nh x) (pairT (succ zero) x))
    (inst3 H (succ zero) (nodeStageOne g c T P x) x) (zeroWindow g s₀ c T P x) (nodeStageOne g c T P x+two)
    e F Mw J U V R Af Ah ε₁ ε₂ ε₃ ε₄ ε₅ ε₆ ε₈ BA D Av S Tr Hd he hF hJ hV apart bnd hμ reachJ
    (buffer_length _ _ _ _ _) (buffer_length _ _ _ _ _) hH hR capF capH hD payChart payModel pay bA anchor far
    cut window headLink

/-- The conclusion of `headed_anchored_start_overlap` is the hypothesis `overlap` of
`HeadGermAgreement.headed_pole_sum_agreement` (a check of the statement; the model bound and the cap
radius of this module are named `Mw`, `Rc` here). -/
example (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (wp ap wm am : PTm 2) (Nh : PTm 1) (H : PTm 3)
    (x e F Mw U V J Ag Ap Am A Ah b Rc Af ε₁ ε₂ ε₃ ε₄ ε₅ ε₆ ε₈ BA D : PTm n)
    (Av S Tr Hd : PTm (n+1)) : True := by
  have ov := @headed_anchored_start_overlap n Γ g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μ ctr wp ap wm am Nh H
    x e F Mw J U V Rc Af Ah ε₁ ε₂ ε₃ ε₄ ε₅ ε₆ ε₈ BA D Av S Tr Hd
  have _chk := fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 =>
    HeadGermAgreement.headed_pole_sum_agreement (Γ := Γ) g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ ctr
      wp ap wm am Nh H x e F Mw U V J Ag Ap Am A Ah b
      (overlap := ov a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22)
  trivial

#print axioms headed_stage_one_overlap
#print axioms headed_anchored_start_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadGermStart

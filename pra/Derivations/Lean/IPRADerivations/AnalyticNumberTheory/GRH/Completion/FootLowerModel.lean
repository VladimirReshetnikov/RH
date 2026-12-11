import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootJoinModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LandauCompanionTruncation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootLowerJet

/-!
# The model at the foot in two degrees, with no upper bound on the higher degree

Notation of `FootJoinStart`, `FootJoinHalf`, `FootJoinModel`: `footProduct … d x` is the model at
the foot in the degree `d`; `halfAgreement F C p` is `|F(u/16) − C(u/16)| ≤ 2^-p` for `|u| ≤ 1`;
`innerAgreement` is the same on `|ζ| ≤ 1/8`; `innerCap P A B` is `|P(u/8)| ≤ A/B` for `|u| ≤ 1`.
`d` is the higher degree, `Kd ≤ d` the lower one. The conclusion of the three theorems is the
hypothesis `closeQ` of `FootJoinHalfStart.vertical_start_half` and of
`FootHeadStart.vertical_start_head`, verbatim:

  `halfAgreement (footProduct … d x) (footProduct … Kd x) e`.

## Results (arbitrary terms, arbitrary context)

* `foot_product_half_close_geometric`: **`FootJoinModel.foot_product_half_close` with the two
  guards of the halves of the head replaced.** There each half carries a cap `A/B` of its
  polynomial of the degree `d` on the inner disk and the guard
  `(d ∸ Kd)·A·2^(e+3+k) ≤ B·2^(Kd+1)`; here the cap is `A` (denominator one) and the guard is
  `A·2^(e+3+k) ≤ 2^Kd` (`LandauCompanionTruncation.buffer_half_down_geometric`). All other
  hypotheses are those of `foot_product_half_close`, unchanged.
* `foot_model_half_close`: **the same conclusion with no hypothesis on the factors of the model.**
  From a chart `F` that agrees with the model of the degree `d` on the inner disk
  (`innerAgreement F (footProduct … d x) pr`, any `pr`), a cap `innerCap F W 1`, `Kd ≤ d`, the guard
  `(1 + W)·2^e ≤ 2^Kd` and `lowG` (`LandauCompanionTruncation.model_half_down_geometric` and
  `FootLowerJet.foot_product_low`). No cap on the unit disk, no truncation of a product, no
  closeness of the charts of the pole sum or of the anchor germs is asked.
* `foot_model_half_close_of_cap`: the same from a cap `innerCap (footProduct … d x) Aq 1` of the
  model itself and the guard `Aq·2^e ≤ 2^Kd`
  (`LandauCompanionTruncation.half_truncation_geometric`).

## Hypotheses that mention the higher degree `d`

* `foot_product_half_close_geometric`: `Kd ≤ d` (lower bound); `closeG`, `closeH` (closeness of
  the charts of the pole sum, of the scaled anchor germs, of the degrees `d` and `Kd`); `capP`,
  `capM` (caps of the halves of the head of the degree `d` on the inner disk); `capF` (a cap of the
  headed table of the degree `d` on the unit disk); `truncD` (the truncation of the product of the
  degree `d + d` to the degree `d` on the unit disk). None has the form of an upper bound on `d`.
  The suppliers of `truncationClose` in this directory (`AnchorGermTruncation.truncation_close_unit`,
  `AnchorGermProduct.product_close`, `ModelJoinTruncation.truncation_close_sharp`) all carry a
  guard with the factor `D ∸ d`; for `truncD` it reads `d·(A·A')·2^(e+2) ≤ 2^(d+1)` (or
  `≤ q^(d+1)`), with caps `A`, `A'` of the factors of the degree `d` on a disk `|ζ| ≤ R`, `R ≥ 2`.
* `foot_model_half_close`: `Kd ≤ d` (lower bound); the agreement and the cap of `F` (in the use
  `F` is the last real window, of the degree `d`); `lowG` (an equation).
* `foot_model_half_close_of_cap`: `Kd ≤ d` (lower bound); the cap of the model of the degree `d`;
  `lowG` (an equation).

## Not proved here

`lowG`: `truncatedTable (polarChart … d) d Kd ≐ polarChart … Kd`, the one named hypothesis of
`FootLowerJet.foot_product_low` (see that module). The caps and the guards.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootLowerModel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalCoefficientScaling (scaled)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length)
open SignedGammaWindowSelection.Grid (scalarAt)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open ChartDictionaryGerms (productTable)
open AnchorGermTable (anchorGerm)
open AnchorGermTruncation (truncatedTable truncationClose)
open AnchorGermProduct (truncatedProduct product_length)
open PoleSumChart (polarChart polar_chart_length)
open PoleSumAnchor (anchor_scaled_length)
open HeadGermFactor (headedTable headed_length)
open FootJoinRestage (restage)
open FootJoinStart (footProduct)
open FootJoinHalf (halfAgreement half_symm half_congr innerCap)
open FootJoinModel (headed_half_close product_half_close)
open LandauCompanionTruncation (half_truncation_geometric buffer_half_down_geometric
  model_half_down_geometric)
open FootLowerJet (foot_product_low)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### From the factors -/

/-- **The change of degree of the model at the foot from the changes of degree of its factors,
with geometric guards for the two halves of the head**: `Ap·2^(e+3+k) ≤ 2^Kd` and
`Am·2^(e+3+k) ≤ 2^Kd` in place of `(d ∸ Kd)·A·2^(e+3+k) ≤ B·2^(Kd+1)`. -/
theorem foot_product_half_close_geometric (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2)
    (lamr : PTm 3) (wp bp wm bm : PTm 2) (Nh T P : PTm 1)
    (d Kd x e k B Ap Am : PTm n)
    (hK : Γ ⊢[PRAAx] le Kd d)
    -- the chart of the pole sum
    (closeG : Γ ⊢[PRAAx] halfAgreement
      (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
        (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) d)
      (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
        (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) Kd)
      (succ (succ e+k)))
    -- the two halves of the head
    (capP : Γ ⊢[PRAAx] innerCap (buffer (restage T wp) (restage T bp) d (inst1 Nh x) x) Ap one)
    (guardP : Γ ⊢[PRAAx] le (Ap*unit (succ (succ (succ e+k)))) (unit Kd))
    (capM : Γ ⊢[PRAAx] innerCap (buffer (restage T wm) (restage T bm) d (inst1 Nh x) x) Am one)
    (guardM : Γ ⊢[PRAAx] le (Am*unit (succ (succ (succ e+k)))) (unit Kd))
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
      (buffer_length _ _ _ _ _) (buffer_length _ _ _ _ _) (polar_chart_length _ _ _ _ _ _ _ _ _ _ _)
      (buffer_length _ _ _ _ _) (buffer_length _ _ _ _ _) closeG
      (half_symm _ _ _ (buffer_half_down_geometric (restage T wp) (restage T bp) d Kd (inst1 Nh x) x
        Ap (succ (succ (succ e+k))) hK capP guardP))
      (half_symm _ _ _ (buffer_half_down_geometric (restage T wm) (restage T bm) d Kd (inst1 Nh x) x
        Am (succ (succ (succ e+k))) hK capM guardM)))
    closeH truncD truncK

/-! ### From a capped chart that agrees with the model -/

/-- **The change of degree of the model at the foot from an agreement with a capped chart**: if
`F` agrees on the inner disk with the model of the degree `d` and `|F| ≤ W` there, then the models
of the degrees `d` and `Kd ≤ d` are within `2^-e` on the half of the inner disk as soon as
`(1 + W)·2^e ≤ 2^Kd`. The model of the degree `Kd` is the low prefix of the model of the degree
`d` by `FootLowerJet.foot_product_low` (hypothesis `lowG`). -/
theorem foot_model_half_close (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2)
    (lamr : PTm 3) (wp bp wm bm : PTm 2) (Nh T P : PTm 1)
    (F d Kd x W e pr : PTm n)
    (hK : Γ ⊢[PRAAx] le Kd d)
    (agree : Γ ⊢[PRAAx] innerAgreement F
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P d x) pr)
    (cap : Γ ⊢[PRAAx] innerCap F W one)
    (guard : Γ ⊢[PRAAx] le ((one+W)*unit e) (unit Kd))
    (lowG : Γ ⊢[PRAAx] truncatedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) d) d Kd ≐
      polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
        (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) Kd) :
    Γ ⊢[PRAAx] halfAgreement
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P d x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P Kd x) e :=
  half_congr _ _ _ _ _ (.eqRefl _)
    (foot_product_low K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P d Kd x hK lowG)
    (model_half_down_geometric F _ d Kd W e pr (product_length _ _ _ _ _) hK agree cap guard)

/-- **The same from a cap `Aq` of the model of the degree `d` on the inner disk**: the guard is
`Aq·2^e ≤ 2^Kd`. -/
theorem foot_model_half_close_of_cap (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2)
    (lamr : PTm 3) (wp bp wm bm : PTm 2) (Nh T P : PTm 1)
    (d Kd x Aq e : PTm n)
    (hK : Γ ⊢[PRAAx] le Kd d)
    (capQ : Γ ⊢[PRAAx] innerCap
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P d x) Aq one)
    (guard : Γ ⊢[PRAAx] le (Aq*unit e) (unit Kd))
    (lowG : Γ ⊢[PRAAx] truncatedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) d) d Kd ≐
      polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
        (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) Kd) :
    Γ ⊢[PRAAx] halfAgreement
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P d x)
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P Kd x) e :=
  half_congr _ _ _ _ _ (.eqRefl _)
    (foot_product_low K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P d Kd x hK lowG)
    (half_truncation_geometric _ d Kd Aq e (product_length _ _ _ _ _) hK capQ guard)

#print axioms foot_product_half_close_geometric
#print axioms foot_model_half_close
#print axioms foot_model_half_close_of_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootLowerModel

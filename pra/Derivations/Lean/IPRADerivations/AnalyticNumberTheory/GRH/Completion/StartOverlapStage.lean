import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StartOverlapPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StartOverlapModel

/-!
# The starting overlap from links at the generic point of the disk

`FinitePolePilotTransfer.chartOverlap New Old k` is a statement at every Gaussian rational point `v`
of the unit disk: `|New(v/8) − Old((4+v)/8)| ≤ 2^-k`. It is therefore exactly the point statement
at the generic point `v = var 0` in the context extended by `|v| ≤ 1` (`diskContext Γ`). No passage
from finitely many points to the disk is involved: a chain of links that is uniform in the point
gives the overlap directly.

* `overlap_of_generic_point`: `chartOverlap New Old k` from the point statement at `var 0`;
* `start_overlap_of_links`: `chartOverlap New Old k` for arbitrary polynomials `New`, `Old` from the
  links of `StartOverlapPoint.start_point_overlap` at the generic point (all link terms and errors
  may depend on the point);
* `stage_one_overlap`: **the starting overlap of a truncated product
  `truncatedProduct (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) H d d d` against a polynomial `Old`**,
  with the model side discharged by `StartOverlapModel.model_point_scaled`
  (`PoleSumChart.polar_chart_error`, `AnchorGermProduct.product_tail`). The errors `ε_i/D` and the
  caps are terms of the outer context (uniform in the point); the values `Av` (anchor), `S` (window
  side over the whole range), `T` (transform over the nodes), `Hd` (head) are terms of the point.

Not proved here (the complete list of hypotheses of `stage_one_overlap`):
(model side, existing suppliers) `he`, `hF`, `hJ`, `hV`, `apart`, `bnd`, `hμ`, `reachJ`, `hH`, `hR`,
`capG`, `capH` (see `StartOverlapModel`), `hD`, the guards `payModel`, `pay`;
(caps) `bΨ` (`|polarModel(c + μ·v/8)| ≤ BΨ`), `bA` (`|Av| ≤ BA`);
(links, at the generic point) `anchor`, `far`, `cut`, `window`, `head`. Their suppliers, and which of
them no theorem supplies, are listed in `StartOverlapLinks`. `head` (the anchored head is small) is
not available for a window whose first node is right of `y = 1`, which is the case of the grid of
the continuation (`StartOverlapLinks`, section 1).
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StartOverlapStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open FinitePolePilotChain (diskCap subst_diskCap)
open FinitePolePilotTransfer (chartOverlap)
open AnchorGermProduct (truncatedProduct)
open ModelJoinProduct (subst_truncatedProduct)
open PoleSumAlgebra (polarModel)
open PoleSumChart (polarApart polarBounds polarRadius polarChart subst_polarApart subst_polarBounds
  subst_polarChart)
open StartOverlapPoint (start_point_overlap)
open StartOverlapModel (model_point_scaled)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The context of the generic point `v = var 0` of the unit disk: `|v| ≤ 1`. -/
abbrev diskContext (Γ : List (Fm PTm n)) : List (Fm PTm (n+1)) :=
  bounded (var 0) one one :: Γ.map Fm.shift

/-- The point `v/8` of the new chart. -/
abbrev newPoint : PTm (n+1) := qmul (radiusPoint one (num 8)) (var 0)

/-- The point `(4+v)/8` of the old chart. -/
abbrev oldPoint : PTm (n+1) := qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) (var 0))

/-- **The overlap is the point statement at the generic point.** -/
theorem overlap_of_generic_point (New Old k : PTm n)
    (h : diskContext Γ ⊢[PRAAx] distanceBounded (evaluate (Syn.shift New) newPoint)
      (evaluate (Syn.shift Old) oldPoint) one (unit (Syn.shift k))) :
    Γ ⊢[PRAAx] chartOverlap New Old k := by
  unfold chartOverlap
  exact .allI (.impI h)

/-- **The overlap of two polynomials from the links at the generic point.** -/
theorem start_overlap_of_links (New Old k : PTm n)
    (Ψv Hv Av S T Hd ε₁ ε₃ ε₄ ε₅ ε₆ ε₇ BΨ BA D : PTm (n+1))
    (hD : diskContext Γ ⊢[PRAAx] le one D)
    (bΨ : diskContext Γ ⊢[PRAAx] bounded Ψv BΨ one) (bA : diskContext Γ ⊢[PRAAx] bounded Av BA one)
    (model : diskContext Γ ⊢[PRAAx] distanceBounded (qmul Ψv Hv) (evaluate (Syn.shift New) newPoint) ε₁ D)
    (anchor : diskContext Γ ⊢[PRAAx] distanceBounded Hv Av ε₃ D)
    (far : diskContext Γ ⊢[PRAAx] distanceBounded Ψv S ε₄ D)
    (cut : diskContext Γ ⊢[PRAAx] distanceBounded S (qadd T Hd) ε₅ D)
    (window : diskContext Γ ⊢[PRAAx] distanceBounded (qmul Av T) (evaluate (Syn.shift Old) oldPoint) ε₆ D)
    (head : diskContext Γ ⊢[PRAAx] bounded (qmul Av Hd) ε₇ D)
    (pay : diskContext Γ ⊢[PRAAx] le ((ε₁+BΨ*ε₃+BA*(ε₄+ε₅)+ε₆+ε₇)*unit (Syn.shift k)) (one*D)) :
    Γ ⊢[PRAAx] chartOverlap New Old k :=
  overlap_of_generic_point New Old k
    (start_point_overlap _ Ψv Hv Av S T Hd _ ε₁ ε₃ ε₄ ε₅ ε₆ ε₇ BΨ BA D _ hD bΨ bA model anchor far cut
      window head pay)

/-- **The starting overlap of the truncated product of a chart of the pole sum and a factor germ**,
with the model side discharged. -/
theorem stage_one_overlap
    (K rb q0 r0 Ru Wu Rt Wt c μ d H Old k e F M J U V R Ag Ah ε₁ ε₃ ε₄ ε₅ ε₆ ε₇ BΨ BA D : PTm n)
    (Av S T Hd : PTm (n+1))
    -- the model side (existing suppliers)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hV : Γ ⊢[PRAAx] le one V)
    (apart : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (reachJ : Γ ⊢[PRAAx] le (U*one*(J*F)) (e*(V*num 8)))
    (hH : Γ ⊢[PRAAx] length H ≐ succ d) (hR : Γ ⊢[PRAAx] le (two*one) R)
    (capG : Γ ⊢[PRAAx] diskCap (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) R one Ag one)
    (capH : Γ ⊢[PRAAx] diskCap H R one Ah one)
    -- the common denominator and the two payments
    (hD : Γ ⊢[PRAAx] le one D)
    (payModel : Γ ⊢[PRAAx] le
      ((Ah*polarRadius Ru Rt F M*((one*one)*unit (succ d))+monus (d+d) d*(Ag*Ah)*(e*pw J (succ d)))*D)
      (ε₁*(e*pw J (succ d)*((one*one)*unit (succ d)))))
    (pay : Γ ⊢[PRAAx] le ((ε₁+BΨ*ε₃+BA*(ε₄+ε₅)+ε₆+ε₇)*unit k) (one*D))
    -- the caps and the links at the generic point
    (bΨ : diskContext Γ ⊢[PRAAx] bounded
      (polarModel (Syn.shift K) (Syn.shift rb) (Syn.shift q0) (Syn.shift r0) (Syn.shift Ru) (Syn.shift Wu)
        (Syn.shift Rt) (Syn.shift Wt) (qadd (Syn.shift c) (qmul (Syn.shift μ) newPoint)))
      (Syn.shift BΨ) one)
    (bA : diskContext Γ ⊢[PRAAx] bounded Av (Syn.shift BA) one)
    (anchor : diskContext Γ ⊢[PRAAx] distanceBounded (evaluate (Syn.shift H) newPoint) Av
      (Syn.shift ε₃) (Syn.shift D))
    (far : diskContext Γ ⊢[PRAAx] distanceBounded
      (polarModel (Syn.shift K) (Syn.shift rb) (Syn.shift q0) (Syn.shift r0) (Syn.shift Ru) (Syn.shift Wu)
        (Syn.shift Rt) (Syn.shift Wt) (qadd (Syn.shift c) (qmul (Syn.shift μ) newPoint)))
      S (Syn.shift ε₄) (Syn.shift D))
    (cut : diskContext Γ ⊢[PRAAx] distanceBounded S (qadd T Hd) (Syn.shift ε₅) (Syn.shift D))
    (window : diskContext Γ ⊢[PRAAx] distanceBounded (qmul Av T) (evaluate (Syn.shift Old) oldPoint)
      (Syn.shift ε₆) (Syn.shift D))
    (head : diskContext Γ ⊢[PRAAx] bounded (qmul Av Hd) (Syn.shift ε₇) (Syn.shift D)) :
    Γ ⊢[PRAAx] chartOverlap (truncatedProduct (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) H d d d) Old k := by
  unfold chartOverlap
  ipra_enter [hv] with [he, hF, hJ, hV, apart, bnd, hμ, reachJ, hH, hR, capG, capH, hD, payModel, pay]
    using [subst_polarApart, subst_polarBounds, subst_bounded, subst_length, subst_diskCap,
      subst_polarChart, subst_truncatedProduct, subst_radiusPoint, subst_unit, PTm.subst_num]
  exact start_point_overlap _ _ _ Av S T Hd _ _ _ _ _ _ _ _ _ _ _ hD bΨ bA
    (model_point_scaled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) _ _ he hF hJ hV apart bnd hμ
      reachJ hH hR capG capH hD payModel hv)
    anchor far cut window head pay

#print axioms overlap_of_generic_point
#print axioms start_overlap_of_links
#print axioms stage_one_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StartOverlapStage

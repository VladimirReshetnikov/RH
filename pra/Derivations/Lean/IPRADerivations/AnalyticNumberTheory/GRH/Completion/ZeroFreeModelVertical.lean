import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeModelCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalCentreBound

/-!
# The two-sided bound of the untwisted root sum at a centre, for the model without partial fractions at `s = 0`

Notation of `VerticalCentreBound` and `ZeroFreeModelCentre`. For an arbitrary canonical Gaussian
rational centre `c` and the chart `Gc = zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d`:

* `zero_free_centre_two_sided`: the conclusion of `VerticalCentreBound.centre_two_sided`,

      `|Σ_u(c)| ≤ Bt + (N/(e·e₀·J^(d+1)) + (Bw + E₁)·ld/ll + Bp + Bm + Bc)·kv/kl`,

  `N = centreNum Ru Rt e F e₀ F₀ M`, from `VerticalBoundAbstract.window_two_sided` and
  `ZeroFreeModelCentre.zero_free_centre_model`.

Against `VerticalCentreBound.centre_two_sided`: the hypotheses `hq0`, `farU0`, `farT0` are absent,
`bnd` is `ZeroFreeModelChart.zeroFreeBounds` (no bound of `q0 = G(0)`, no weight divided by
`r0 − p`), `hWu`, `hWt` are `ZeroFreeModelAlgebra.reducedFrom`, and `far0 : |c − r0| ≥ e₀/F₀` is
added.

Not proved here (explicit hypotheses): the bound `Bw` of the window off the axis, the agreement off
the axis, the lower bound of the anchor scalar, the bounds of the two halves of the head, the bound
`Bt` of the twisted root sum, the germ hypotheses, the dictionary and the explicit part.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeModelVertical

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qmul qzero canonical positive_product)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open AnchorGermTable (anchorGerm)
open PoleSumChart (polarApart)
open PositivityBoundCentre (headed_value_form)
open VerticalBoundAbstract (window_two_sided twoSidedNum twoSidedDen)
open VerticalCentreBound (root_sum_canonical)
open ZeroFreeModelAlgebra (reducedFrom)
open ZeroFreeModelChart (zeroFreeBounds zeroFreeChart centreNum)
open ZeroFreeModelCentre (zero_free_centre_model)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The two-sided bound of the untwisted root sum at a centre of a germ of the headed model, for
the model without partial fractions at `s = 0`**:
`|Σ_u(c)| ≤ Bt + (N/(e·e₀·J^(d+1)) + (Bw + E₁)·ld/ll + Bp + Bm + Bc)·kv/kl`. -/
theorem zero_free_centre_two_sided (W K rb κ f r0 Ru Wu Rt Wt c μ d κa lam Hp Hm : PTm n)
    (e F e₀ F₀ M J Bwn Bwd E1n E1d ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd : PTm n)
    -- the continuation
    (hBw : Γ ⊢[PRAAx] le one Bwd)
    (window : Γ ⊢[PRAAx] bounded W Bwn Bwd)
    (agree : Γ ⊢[PRAAx] distanceBounded W
      (qsub
        (qmul (evaluate (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d)
            (qmul (radiusPoint one (num 8)) qzero))
          (evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero)))
        (qmul (qsub Hp Hm)
          (evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero))))
      E1n E1d)
    (hE1 : Γ ⊢[PRAAx] le one E1d)
    -- the head
    (hBp : Γ ⊢[PRAAx] le one Bpd) (hBm : Γ ⊢[PRAAx] le one Bmd)
    (headPos : Γ ⊢[PRAAx] bounded Hp Bpn Bpd) (headNeg : Γ ⊢[PRAAx] bounded Hm Bmn Bmd)
    -- the anchor value
    (hll : Γ ⊢[PRAAx] le one ll) (hld : Γ ⊢[PRAAx] le one ld)
    (lamLower : Γ ⊢[PRAAx] lower lam ll ld)
    -- the germ
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M)
    -- the dictionary
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] reducedFrom Wu Ru (qnegative (reciprocal f)) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] reducedFrom Wt Rt (reciprocal f) r0 (length Rt))
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F)
    -- the explicit part at `s = c − r0`
    (hkl : Γ ⊢[PRAAx] le one kl) (hkv : Γ ⊢[PRAAx] le one kv) (hBc : Γ ⊢[PRAAx] le one Bcd)
    (explicitPart : Γ ⊢[PRAAx] bounded
      (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0)) Bcn Bcd)
    (weightLower : Γ ⊢[PRAAx] lower (ReferenceModelAlgebra.factor f (qsub c r0)) kl kv)
    -- the twisted root sum at the centre
    (hBt : Γ ⊢[PRAAx] le one Btd)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) c) Btn Btd) :
    Γ ⊢[PRAAx] bounded (rootSum Ru (length Ru) c)
      (twoSidedNum Bwn Bwd E1n E1d ll ld Bpn Bpd Bmn Bmd (centreNum Ru Rt e F e₀ F₀ M)
        ((e*e₀)*pw J (succ d)) kl kv Bcn Bcd Btn Btd)
      (twoSidedDen Bwd E1d ll Bpd Bmd ((e*e₀)*pw J (succ d)) kl Bcd Btd) :=
  window_two_sided W (evaluate (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d) qzero) Hp Hm lam
    (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0))
    (ReferenceModelAlgebra.factor f (qsub c r0)) (rootSum Ru (length Ru) c)
    (rootSum Rt (length Rt) c) Bwn Bwd E1n E1d ll ld Bpn Bpd Bmn Bmd (centreNum Ru Rt e F e₀ F₀ M)
    ((e*e₀)*pw J (succ d)) kl kv Bcn Bcd Btn Btd hBw hE1 hll hld hBp hBm
    (positive_product _ _ (positive_product _ _ he he₀)
      (pw_one_le (le_trans Common.one_le_two hJ) _)) hkl hkv hBc hBt
    (root_sum_canonical Ru (length Ru) c) window
    (distance_congr (.eqRefl _) (headed_value_form _ κa d lam Hp Hm) (.eqRefl _) (.eqRefl _) agree)
    lamLower headPos headNeg
    (zero_free_centre_model K rb κ f r0 Ru Wu Rt Wt c μ d e F e₀ F₀ M J he hF he₀ hF₀ hJ hc far far0
      bnd hκ hWu hWt farU1 farT1 far1)
    weightLower explicitPart twisted

#print axioms zero_free_centre_two_sided

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeModelVertical

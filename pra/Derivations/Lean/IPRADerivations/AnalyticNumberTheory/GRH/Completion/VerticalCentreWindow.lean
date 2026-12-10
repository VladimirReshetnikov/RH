import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalCentreBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalDominationCentre

/-!
# The bound of the window off the real axis, and the two-sided bound from the first centre

Notation of `VerticalWindowFamily`, `VerticalDominationCentre`: the window along a vertical path is
`vertWindow Wv a Nw Kp`; its chart at the stage `t` (demand `qd`, datum `x`) is
`inst3 (vertWindow Wv a Nw Kp) t qd x`, with the value at the centre

    `V_t = Σ_{i<Nw(x)} Wv_i(x)·λ_i(x)^t`,       `V_0 = Σ_{i<Nw(x)} Wv_i(x)`.

If the weights `Wv_i(x)` are nonnegative reals, the arguments `a_i(x)` purely imaginary with
`|a_i(x)| ≤ R`, `Kp(x) ≐ anchorDegree R p` and `t ≤ 2^p`, then `|V_t| ≤ 3·|V_0|`
(`VerticalDominationCentre.vert_window_domination_three`): the finite form of
`|F(σ + iτ)| ≤ F(σ)` for the transform of a positive measure. This is the hypothesis `window` of
`VerticalCentreBound.centre_two_sided` for `W = V_t`.

## Results (arbitrary terms, arbitrary context)

* `stage_zero_bound`: `|Σ_{i<Nw(x)} Wv_i(x)| ≤ Bn/Bd` gives the bound `Bn/Bd` of the value at the
  centre of the stage `0` (any demand `q₀`; no hypothesis on the weights);
* `vert_window_bound`: `window : bounded V_t (Bn·3) Bd` from the bound `Bn/Bd` of the value at the
  centre of the stage `0`;
* `vert_window_bound_sum`: the same from `|Σ_{i<Nw(x)} Wv_i(x)| ≤ Bn/Bd`;
* `centre_two_sided_window`: **`centre_two_sided` for `W = V_t` with `window` replaced by the bound
  `Bn/Bd` of the value at the first centre:**

      `|Σ_u(c)| ≤ Bt + (A/(e·J^(d+1)) + (3·Bn/Bd + E₁)·ld/ll + Bp + Bm + Bc)·kv/kl`

  (`twoSidedNum`, `twoSidedDen` with `Bwn = Bn·3`, `Bwd = Bd`).

Not proved here (explicit hypotheses): the weights are nonnegative reals (`posW`), the arguments
are purely imaginary (`imagA`) and bounded by `R` (`rowsA`), `1 ≤ R`, `1 ≤ Bd`,
`Kp(x) ≐ anchorDegree R p`, `t ≤ 2^p`, the bound `Bn/Bd` of the value at the first centre; and
every hypothesis of `centre_two_sided` other than `window` and `1 ≤ Bwd`. In particular the
agreement `agree` of the window value `V_t` with the headed model at the centre `c` is an input:
nothing here relates the vertical window to the pole-sum chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCentreWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianExponentialImaginaryAxis (imaginary)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate qmul qzero canonical)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal bound_congr)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianUniformFiniteSumBound (summandsBounded)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open AnchorGermTable (anchorGerm)
open AnchorGermOverlap (anchorDegree)
open PoleSumAlgebra (weightsFrom)
open PoleSumChart (polarApart polarBounds polarRadius polarChart)
open AgreementEndpointCentre (centrePoint)
open VerticalWindowFamily (vertWindow vert_window_at)
open VerticalDominationRows (imaginaryTerms)
open VerticalDominationCentre (stage_zero_centre vert_window_domination_three)
open VerticalBoundAbstract (twoSidedNum twoSidedDen)
open VerticalCentreBound (centre_two_sided)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The value at the centre of the stage `0` is the sum of the weights. -/
theorem stage_zero_bound (Wv a : PTm 2) (Nw Kp : PTm 1) (q0 x Bn Bd : PTm n)
    (h : Γ ⊢[PRAAx] bounded (sum Wv (inst1 Nw x) x) Bn Bd) :
    Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow Wv a Nw Kp) zero q0 x) centrePoint) Bn Bd := by
  rw [vert_window_at]
  exact bound_congr (stage_zero_centre Wv a Kp _ _ x).eqSymm (.eqRefl _) (.eqRefl _) h

/-- **The bound of the window off the real axis**: `|V_t| ≤ 3·Bn/Bd` for `t ≤ 2^p` from
`|V_0| ≤ Bn/Bd`. -/
theorem vert_window_bound (Wv a : PTm 2) (Nw Kp : PTm 1) (t qd q0 x R p Bn Bd : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hBd : Γ ⊢[PRAAx] le one Bd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p) (ht : Γ ⊢[PRAAx] le t (pw two p))
    (posW : Γ ⊢[PRAAx] positiveTerms Wv (inst1 Nw x) x)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a (inst1 Nw x) x)
    (h0 : Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow Wv a Nw Kp) zero q0 x) centrePoint)
      Bn Bd) :
    Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow Wv a Nw Kp) t qd x) centrePoint)
      (Bn*num 3) Bd :=
  vert_window_domination_three Wv a Nw Kp t qd q0 x R p Bn Bd hR hBd hK ht posW rowsA imagA h0

/-- The same from the bound of the sum of the weights. -/
theorem vert_window_bound_sum (Wv a : PTm 2) (Nw Kp : PTm 1) (t qd x R p Bn Bd : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hBd : Γ ⊢[PRAAx] le one Bd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p) (ht : Γ ⊢[PRAAx] le t (pw two p))
    (posW : Γ ⊢[PRAAx] positiveTerms Wv (inst1 Nw x) x)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a (inst1 Nw x) x)
    (h0 : Γ ⊢[PRAAx] bounded (sum Wv (inst1 Nw x) x) Bn Bd) :
    Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow Wv a Nw Kp) t qd x) centrePoint)
      (Bn*num 3) Bd :=
  vert_window_bound Wv a Nw Kp t qd qd x R p Bn Bd hR hBd hK ht posW rowsA imagA
    (stage_zero_bound Wv a Nw Kp qd x Bn Bd h0)

/-- **The two-sided bound of the untwisted root sum at a centre of the vertical path from the
value of the window at the first centre.**
`|Σ_u(c)| ≤ Bt + (A/(e·J^(d+1)) + (3·Bn/Bd + E₁)·ld/ll + Bp + Bm + Bc)·kv/kl`. -/
theorem centre_two_sided_window (Wv a : PTm 2) (Nw Kp : PTm 1) (t qd q0v x R p Bn Bd : PTm n)
    (K rb q0 κ f r0 Ru Wu Rt Wt c μ d κa lam Hp Hm : PTm n)
    (e F Mw J E1n E1d ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd : PTm n)
    -- the window along the vertical path
    (hR : Γ ⊢[PRAAx] le one R) (hBd : Γ ⊢[PRAAx] le one Bd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p) (ht : Γ ⊢[PRAAx] le t (pw two p))
    (posW : Γ ⊢[PRAAx] positiveTerms Wv (inst1 Nw x) x)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a (inst1 Nw x) x)
    (h0 : Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow Wv a Nw Kp) zero q0v x) centrePoint)
      Bn Bd)
    -- the continuation
    (agree : Γ ⊢[PRAAx] distanceBounded
      (evaluate (inst3 (vertWindow Wv a Nw Kp) t qd x) centrePoint)
      (qsub
        (qmul (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d)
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
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt Mw)
    -- the dictionary
    (hq0 : Γ ⊢[PRAAx] q0 ≐ logMean f (rootSum Ru (length Ru) r0) (rootSum Rt (length Rt) r0))
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] weightsFrom Wu Ru (reciprocal f) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] weightsFrom Wt Rt (qnegative (reciprocal f)) r0 (length Rt))
    (farU0 : Γ ⊢[PRAAx] factorsApart Ru r0 e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT0 : Γ ⊢[PRAAx] factorsApart Rt r0 e F)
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
      (twoSidedNum (Bn*num 3) Bd E1n E1d ll ld Bpn Bpd Bmn Bmd (polarRadius Ru Rt F Mw)
        (e*pw J (succ d)) kl kv Bcn Bcd Btn Btd)
      (twoSidedDen Bd E1d ll Bpd Bmd (e*pw J (succ d)) kl Bcd Btd) :=
  centre_two_sided (evaluate (inst3 (vertWindow Wv a Nw Kp) t qd x) centrePoint) K rb q0 κ f r0 Ru
    Wu Rt Wt c μ d κa lam Hp Hm e F Mw J (Bn*num 3) Bd E1n E1d ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd
    Btn Btd hBd
    (vert_window_bound Wv a Nw Kp t qd q0v x R p Bn Bd hR hBd hK ht posW rowsA imagA h0)
    agree hE1 hBp hBm headPos headNeg hll hld lamLower he hF hJ hc far bnd hq0 hκ hWu hWt farU0
    farU1 farT0 farT1 far1 hkl hkv hBc explicitPart weightLower hBt twisted

#print axioms stage_zero_bound
#print axioms vert_window_bound
#print axioms vert_window_bound_sum
#print axioms centre_two_sided_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCentreWindow

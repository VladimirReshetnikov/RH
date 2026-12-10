import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityBoundAbstract
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScheduleGuardsUnit

/-!
# From a bound of the window to a two-sided bound of the untwisted root sum

## The reference argument

`Lib/Analytic/Landau.lean`, lines 217–256 (`IsPolar.landau`): the continued transform `Ψ` agrees
with the transform `F` of a nonnegative measure to the right of the real abscissa `a`, and `F` is
analytic there, so `Ψ` has no pole with real part `> a`, on or off the real axis. The finite form
of "`F` is analytic at `σ + iτ`" is a bound: a quadrature with nonnegative weights satisfies
`|F(σ + iτ)| ≤ F(σ)`, and `F(σ)` is bounded on the real segment by the margins obtained there.

On the real axis `PositivityBoundAbstract.positivity_upper` uses the sign of the window and gives
a bound from one side. Off the axis there is no sign; a bound of the modulus of the window gives a
bound of the modulus of the root sum.

## The finite form (arbitrary terms)

Values: `W` (window), `G` (the base germ), `Hp`, `Hm` (the two halves of the head), `lam` (the
anchor scalar), `C` (regular part), `k` (factor), `Su`, `St` (the two root sums). Hypotheses:

* `|W| ≤ Bw`, `|W − lam·(G − (Hp − Hm))| ≤ E₁`, `|lam| ≥ ll/ld`;
* `|Hp| ≤ Bp`, `|Hm| ≤ Bm`;
* `|G − (C − k·(Su − St))| ≤ E₂`, `|k| ≥ kl/kv`, `|C| ≤ Bc`;
* `|St| ≤ Bt`, and `Su` canonical.

Then (`window_two_sided`)

    `|Su| ≤ Bt + (E₂ + (Bw + E₁)·ld/ll + Bp + Bm + Bc)·kv/kl`,

as `bounded Su (twoSidedNum …) (twoSidedDen …)`. Proof: `lam·F = W − (W − lam·F)`,
`F = G − (Hp − Hm)`, so `|F| ≤ (Bw + E₁)·ld/ll` (`ScheduleGuardsUnit.cancel_lower`);
`k·(Su − St) = (G − (C − k(Su − St))) − ((F + Hp) − Hm) + C`, and `cancel_lower` again. No sign,
no reality and no upper bound of `lam` or `k` is used: the statement holds at any Gaussian
rational point.

* `step_of_bound`: **the step hypothesis in any direction.** `|Su| ≤ N/D` and a step `h` with
  `|h| ≤ A/E` (any Gaussian rational, for instance `i/S`) give `re(h·Su) ≤ (N·A)/(D·E)`, in the
  format `upper (fstT (qmul h Su)) (fstT qzero) Gn Gd` of `RealSegmentMargin.positivityStage` and
  `MarginStepTable.margin_step_near`. With this the margin propagation needs no sign of the step.

Not proved here: every displayed hypothesis. In particular the bound `Bw` of the window off the
real axis (domination by the window at the real point with the same real part), the agreement off
the axis, and the bound `Bt` of the twisted root sum off the axis are inputs.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalBoundAbstract

open_ipra
open LeanProofs.IPRA.Analysis
open RationalValueBounds (upper)
open GaussianRationalHorner (qzero qadd qmul canonical positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded qsub_canonical)
open GaussianRationalReciprocal (bound_congr bounded_sum bounded_difference bounded_product)
open GaussianRationalLowerBounds (lower)
open RealClusterSign (real_part_ceiling)
open ScheduleGuardsUnit (cancel_lower)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scaled_value (W lam F : PTm n) :
    Γ ⊢[PRAAx] qsub W (qsub W (qmul lam F)) ≐ qmul F lam := by
  ipra_gauss_eq

private theorem factor_value (G Hp Hm C k Su St : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub (qsub G (qsub C (qmul k (qsub Su St))))
      (qsub (qadd (qsub G (qsub Hp Hm)) Hp) Hm)) C ≐ qmul (qsub Su St) k := by
  ipra_gauss_eq

/-- The numerator of `(Bw + E₁)·ld/ll`, the bound of `F = G − (Hp − Hm)`. -/
abbrev innerNum (Bwn Bwd E1n E1d ld : PTm n) : PTm n := (Bwn*E1d+E1n*Bwd)*ld

/-- The denominator of `(Bw + E₁)·ld/ll`. -/
abbrev innerDen (Bwd E1d ll : PTm n) : PTm n := Bwd*E1d*ll

/-- The numerator of `Fb + Bp + Bm`, the bound of `G = (F + Hp) − Hm`. -/
abbrev germNum (Fn Fd Bpn Bpd Bmn Bmd : PTm n) : PTm n := (Fn*Bpd+Bpn*Fd)*Bmd+Bmn*(Fd*Bpd)

/-- The denominator of `Fb + Bp + Bm`. -/
abbrev germDen (Fd Bpd Bmd : PTm n) : PTm n := Fd*Bpd*Bmd

/-- The numerator of `(E₂ + Gb + Bc)·kv/kl`, the bound of `Su − St`. -/
abbrev differenceNum (Xn Xd E2n E2d Bcn Bcd kv : PTm n) : PTm n :=
  ((E2n*Xd+Xn*E2d)*Bcd+Bcn*(E2d*Xd))*kv

/-- The denominator of `(E₂ + Gb + Bc)·kv/kl`. -/
abbrev differenceDen (Xd E2d Bcd kl : PTm n) : PTm n := E2d*Xd*Bcd*kl

/-- The numerator of the two-sided bound `Bt + (E₂ + (Bw + E₁)·ld/ll + Bp + Bm + Bc)·kv/kl`. -/
abbrev twoSidedNum (Bwn Bwd E1n E1d ll ld Bpn Bpd Bmn Bmd E2n E2d kl kv Bcn Bcd Btn Btd : PTm n) :
    PTm n :=
  Btn*differenceDen (germDen (innerDen Bwd E1d ll) Bpd Bmd) E2d Bcd kl+
    differenceNum (germNum (innerNum Bwn Bwd E1n E1d ld) (innerDen Bwd E1d ll) Bpn Bpd Bmn Bmd)
      (germDen (innerDen Bwd E1d ll) Bpd Bmd) E2n E2d Bcn Bcd kv*Btd

/-- The denominator of the two-sided bound. -/
abbrev twoSidedDen (Bwd E1d ll Bpd Bmd E2d kl Bcd Btd : PTm n) : PTm n :=
  Btd*differenceDen (germDen (innerDen Bwd E1d ll) Bpd Bmd) E2d Bcd kl

/-- **The bound of the difference of the two root sums from a bound of the window.**
`|Su − St| ≤ (E₂ + (Bw + E₁)·ld/ll + Bp + Bm + Bc)·kv/kl`. -/
theorem window_difference_bound
    (W G Hp Hm lam C k Su St Bwn Bwd E1n E1d ll ld Bpn Bpd Bmn Bmd E2n E2d kl kv Bcn Bcd : PTm n)
    (hBw : Γ ⊢[PRAAx] le one Bwd) (hE1 : Γ ⊢[PRAAx] le one E1d) (hll : Γ ⊢[PRAAx] le one ll)
    (hld : Γ ⊢[PRAAx] le one ld) (hBp : Γ ⊢[PRAAx] le one Bpd) (hBm : Γ ⊢[PRAAx] le one Bmd)
    (hE2 : Γ ⊢[PRAAx] le one E2d) (hkl : Γ ⊢[PRAAx] le one kl) (hkv : Γ ⊢[PRAAx] le one kv)
    (hBc : Γ ⊢[PRAAx] le one Bcd)
    (window : Γ ⊢[PRAAx] bounded W Bwn Bwd)
    (agree : Γ ⊢[PRAAx] distanceBounded W (qmul lam (qsub G (qsub Hp Hm))) E1n E1d)
    (lamLower : Γ ⊢[PRAAx] lower lam ll ld)
    (headPos : Γ ⊢[PRAAx] bounded Hp Bpn Bpd) (headNeg : Γ ⊢[PRAAx] bounded Hm Bmn Bmd)
    (model : Γ ⊢[PRAAx] distanceBounded G (qsub C (qmul k (qsub Su St))) E2n E2d)
    (factorLower : Γ ⊢[PRAAx] lower k kl kv)
    (regular : Γ ⊢[PRAAx] bounded C Bcn Bcd) :
    Γ ⊢[PRAAx] bounded (qsub Su St)
      (differenceNum (germNum (innerNum Bwn Bwd E1n E1d ld) (innerDen Bwd E1d ll) Bpn Bpd Bmn Bmd)
        (germDen (innerDen Bwd E1d ll) Bpd Bmd) E2n E2d Bcn Bcd kv)
      (differenceDen (germDen (innerDen Bwd E1d ll) Bpd Bmd) E2d Bcd kl) := by
  have hWE : Γ ⊢[PRAAx] le one (Bwd*E1d) := positive_product _ _ hBw hE1
  have hFd : Γ ⊢[PRAAx] le one (innerDen Bwd E1d ll) := positive_product _ _ hWE hll
  -- the scaled value `lam·F` and the division by the anchor scalar
  have b1 : Γ ⊢[PRAAx] bounded (qsub W (qsub W (qmul lam (qsub G (qsub Hp Hm)))))
      (Bwn*E1d+E1n*Bwd) (Bwd*E1d) :=
    bounded_difference _ _ _ _ _ _ hBw hE1 window agree
  have bF : Γ ⊢[PRAAx] bounded (qsub G (qsub Hp Hm)) (innerNum Bwn Bwd E1n E1d ld)
      (innerDen Bwd E1d ll) :=
    cancel_lower _ lam _ _ ll ld (qsub_canonical _ _) hWE hll hld lamLower
      (bound_congr (scaled_value W lam _) (.eqRefl _) (.eqRefl _) b1)
  -- the base germ
  have hFp : Γ ⊢[PRAAx] le one (innerDen Bwd E1d ll*Bpd) := positive_product _ _ hFd hBp
  have hXd : Γ ⊢[PRAAx] le one (germDen (innerDen Bwd E1d ll) Bpd Bmd) :=
    positive_product _ _ hFp hBm
  have bG : Γ ⊢[PRAAx] bounded (qsub (qadd (qsub G (qsub Hp Hm)) Hp) Hm)
      (germNum (innerNum Bwn Bwd E1n E1d ld) (innerDen Bwd E1d ll) Bpn Bpd Bmn Bmd)
      (germDen (innerDen Bwd E1d ll) Bpd Bmd) :=
    bounded_difference _ _ _ _ _ _ hFp hBm (bounded_sum _ _ _ _ _ _ hFd hBp bF headPos) headNeg
  -- the model, the regular part, and the division by the factor
  have hEX : Γ ⊢[PRAAx] le one (E2d*germDen (innerDen Bwd E1d ll) Bpd Bmd) :=
    positive_product _ _ hE2 hXd
  have bK := bounded_sum _ _ _ _ _ _ hEX hBc
    (bounded_difference _ _ _ _ _ _ hE2 hXd model bG) regular
  exact cancel_lower _ k _ _ kl kv (qsub_canonical _ _) (positive_product _ _ hEX hBc) hkl hkv
    factorLower (bound_congr (factor_value G Hp Hm C k Su St) (.eqRefl _) (.eqRefl _) bK)

/-- **From a bound of the window to the two-sided bound of the untwisted root sum.**
`|Su| ≤ Bt + (E₂ + (Bw + E₁)·ld/ll + Bp + Bm + Bc)·kv/kl`. -/
theorem window_two_sided
    (W G Hp Hm lam C k Su St Bwn Bwd E1n E1d ll ld Bpn Bpd Bmn Bmd E2n E2d kl kv Bcn Bcd Btn Btd :
      PTm n)
    (hBw : Γ ⊢[PRAAx] le one Bwd) (hE1 : Γ ⊢[PRAAx] le one E1d) (hll : Γ ⊢[PRAAx] le one ll)
    (hld : Γ ⊢[PRAAx] le one ld) (hBp : Γ ⊢[PRAAx] le one Bpd) (hBm : Γ ⊢[PRAAx] le one Bmd)
    (hE2 : Γ ⊢[PRAAx] le one E2d) (hkl : Γ ⊢[PRAAx] le one kl) (hkv : Γ ⊢[PRAAx] le one kv)
    (hBc : Γ ⊢[PRAAx] le one Bcd) (hBt : Γ ⊢[PRAAx] le one Btd)
    (hSu : Γ ⊢[PRAAx] canonical Su)
    (window : Γ ⊢[PRAAx] bounded W Bwn Bwd)
    (agree : Γ ⊢[PRAAx] distanceBounded W (qmul lam (qsub G (qsub Hp Hm))) E1n E1d)
    (lamLower : Γ ⊢[PRAAx] lower lam ll ld)
    (headPos : Γ ⊢[PRAAx] bounded Hp Bpn Bpd) (headNeg : Γ ⊢[PRAAx] bounded Hm Bmn Bmd)
    (model : Γ ⊢[PRAAx] distanceBounded G (qsub C (qmul k (qsub Su St))) E2n E2d)
    (factorLower : Γ ⊢[PRAAx] lower k kl kv)
    (regular : Γ ⊢[PRAAx] bounded C Bcn Bcd)
    (twisted : Γ ⊢[PRAAx] bounded St Btn Btd) :
    Γ ⊢[PRAAx] bounded Su
      (twoSidedNum Bwn Bwd E1n E1d ll ld Bpn Bpd Bmn Bmd E2n E2d kl kv Bcn Bcd Btn Btd)
      (twoSidedDen Bwd E1d ll Bpd Bmd E2d kl Bcd Btd) := by
  have hXd : Γ ⊢[PRAAx] le one (germDen (innerDen Bwd E1d ll) Bpd Bmd) :=
    positive_product _ _ (positive_product _ _
      (positive_product _ _ (positive_product _ _ hBw hE1) hll) hBp) hBm
  have hDd : Γ ⊢[PRAAx] le one
      (differenceDen (germDen (innerDen Bwd E1d ll) Bpd Bmd) E2d Bcd kl) :=
    positive_product _ _ (positive_product _ _ (positive_product _ _ hE2 hXd) hBc) hkl
  have d := window_difference_bound W G Hp Hm lam C k Su St Bwn Bwd E1n E1d ll ld Bpn Bpd Bmn Bmd
    E2n E2d kl kv Bcn Bcd hBw hE1 hll hld hBp hBm hE2 hkl hkv hBc window agree lamLower headPos
    headNeg model factorLower regular
  exact bound_congr (GaussianRationalLinearProduct.add_sub_right St Su hSu) (.eqRefl _) (.eqRefl _)
    (bounded_sum _ _ _ _ _ _ hBt hDd twisted d)

/-- **The step hypothesis in any direction.** `|Su| ≤ N/D` and `|h| ≤ A/E` give
`re(h·Su) ≤ 0 + (A·N)/(E·D)`. -/
theorem step_of_bound (h Su N D A E : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le one E) (hh : Γ ⊢[PRAAx] bounded h A E)
    (hS : Γ ⊢[PRAAx] bounded Su N D) :
    Γ ⊢[PRAAx] upper (fstT (qmul h Su)) (fstT (qzero : PTm n)) (A*N) (E*D) :=
  real_part_ceiling (qmul h Su) (A*N) (E*D) (positive_product _ _ hE hD)
    (bounded_product _ _ _ _ _ _ hE hD hh hS)

#print axioms window_difference_bound
#print axioms window_two_sided
#print axioms step_of_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalBoundAbstract

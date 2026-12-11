import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalBoundAbstract

/-!
# An upper bound of the window from a two-sided bound of the untwisted root sum

## The question

`PositivityBoundAbstract.positivity_upper` goes from the sign of the window to a ONE-sided bound of
the untwisted root sum, and `VerticalBoundAbstract.window_two_sided` goes from a bound of the
modulus of the window to a two-sided bound of the root sum. Off the real axis the bound of the
window is the domination by its value at the foot, so an UPPER bound of the window at a real point
is needed. This module is the converse direction of `window_two_sided`: from bounds of the moduli
of the two root sums to a bound of the modulus of the window.

## The finite form (arbitrary terms)

Values: `W` (window), `G` (the base germ), `Hp`, `Hm` (the two halves of the head), `lam` (the
anchor scalar), `C` (regular part), `k` (factor), `Su`, `St` (the two root sums). Hypotheses:

* `|W − lam·(G − (Hp − Hm))| ≤ E₁`, `|lam| ≤ Λ`;
* `|Hp| ≤ Bp`, `|Hm| ≤ Bm`;
* `|G − (C − k·(Su − St))| ≤ E₂`, `|k| ≤ ku`, `|C| ≤ Bc`;
* `|Su| ≤ Bu`, `|St| ≤ Bt`.

## Results

* `germ_bound`: `|G| ≤ E₂ + Bc + ku·(Bu + Bt)`;
* `model_value_bound`: `|lam·(G − (Hp − Hm))| ≤ Λ·(E₂ + Bc + ku·(Bu + Bt) + Bp + Bm)`;
* `window_upper`: **`|W| ≤ E₁ + Λ·(E₂ + Bc + ku·(Bu + Bt) + Bp + Bm)`**, as
  `bounded W (capNum …) (capDen …)`;
* `cap_den_positive`: the denominator is positive.

No sign, no reality, no canonicity and no LOWER bound of `lam` or `k` is used; the statement holds
at any Gaussian rational point. Against `window_two_sided` the lower bounds `|lam| ≥ ll/ld`,
`|k| ≥ kl/kv` are replaced by the upper bounds `|lam| ≤ Λ`, `|k| ≤ ku`, and the bound `Bw` of the
window by the bound `Bu` of the untwisted root sum.

## Use (not a Lean statement)

The bound of the vertical leg is `(Bw + E₁′)·ld/ll` with `Bw = 3·|W(foot)|` and `ll/ld` a lower
bound of the anchor scalar of the vertical path, which starts at the anchor scalar of the foot.
With `Bw` from `window_upper` this is `3·(Λ·ld/ll)·(E₂ + Bc + ku·(Bu + Bt) + Bp + Bm)` plus error
terms divided by the anchor scalar: only the RATIO of the upper bound `Λ` of the anchor scalar at
the foot to the lower bound `ll/ld` enters. The ratio is bounded when both bounds are read from the
same value; it is not bounded by the pair `ScheduleGuardsUnit.schedule_scalar_unit` (`Λ0`,
independent of the stage) and `AnchorScalarLower.schedule_scalar_lower` (decaying geometrically in
the stage).

Not proved here: every displayed hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowTwoSidedAbstract

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (bounded_difference bounded_product)
open GaussianReconstructionRoots (norm_from_distance)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The constants -/

/-- The numerator of `Bu + Bt`. -/
abbrev rootsNum (Bun Bud Btn Btd : PTm n) : PTm n := Bun*Btd+Btn*Bud

/-- The denominator of `Bu + Bt`. -/
abbrev rootsDen (Bud Btd : PTm n) : PTm n := Bud*Btd

/-- The numerator of `Bc + ku·R`, `R = Rn/Rd` the bound of `Su − St`. -/
abbrev modelNum (kun kud Bcn Bcd Rn Rd : PTm n) : PTm n := Bcn*(kud*Rd)+kun*Rn*Bcd

/-- The denominator of `Bc + ku·R`. -/
abbrev modelDen (kud Bcd Rd : PTm n) : PTm n := Bcd*(kud*Rd)

/-- The numerator of `E₂ + M`, `M = Mn/Md` the bound of the split model. -/
abbrev germNum (E2n E2d Mn Md : PTm n) : PTm n := E2n*Md+Mn*E2d

/-- The denominator of `E₂ + M`. -/
abbrev germDen (E2d Md : PTm n) : PTm n := E2d*Md

/-- The numerator of `Gb + (Bp + Bm)`, `Gb = Gn/Gd` the bound of the base germ. -/
abbrev headedNum (Gn Gd Bpn Bpd Bmn Bmd : PTm n) : PTm n := Gn*(Bpd*Bmd)+(Bpn*Bmd+Bmn*Bpd)*Gd

/-- The denominator of `Gb + (Bp + Bm)`. -/
abbrev headedDen (Gd Bpd Bmd : PTm n) : PTm n := Gd*(Bpd*Bmd)

/-- The numerator of `E₂ + Bc + ku·(Bu + Bt)`, the bound of the base germ. -/
abbrev baseNum (E2n E2d kun kud Bcn Bcd Bun Bud Btn Btd : PTm n) : PTm n :=
  germNum E2n E2d (modelNum kun kud Bcn Bcd (rootsNum Bun Bud Btn Btd) (rootsDen Bud Btd))
    (modelDen kud Bcd (rootsDen Bud Btd))

/-- The denominator of `E₂ + Bc + ku·(Bu + Bt)`. -/
abbrev baseDen (E2d kud Bcd Bud Btd : PTm n) : PTm n :=
  germDen E2d (modelDen kud Bcd (rootsDen Bud Btd))

/-- The numerator of `Λ·(E₂ + Bc + ku·(Bu + Bt) + Bp + Bm)`, the bound of the value of the model. -/
abbrev valueNum (Λn Bpn Bpd Bmn Bmd E2n E2d kun kud Bcn Bcd Bun Bud Btn Btd : PTm n) : PTm n :=
  Λn*headedNum (baseNum E2n E2d kun kud Bcn Bcd Bun Bud Btn Btd) (baseDen E2d kud Bcd Bud Btd)
    Bpn Bpd Bmn Bmd

/-- The denominator of `Λ·(E₂ + Bc + ku·(Bu + Bt) + Bp + Bm)`. -/
abbrev valueDen (Λd Bpd Bmd E2d kud Bcd Bud Btd : PTm n) : PTm n :=
  Λd*headedDen (baseDen E2d kud Bcd Bud Btd) Bpd Bmd

/-- The numerator of the bound `E₁ + Λ·(E₂ + Bc + ku·(Bu + Bt) + Bp + Bm)` of the window. -/
abbrev capNum (E1n E1d Λn Λd Bpn Bpd Bmn Bmd E2n E2d kun kud Bcn Bcd Bun Bud Btn Btd : PTm n) :
    PTm n :=
  E1n*valueDen Λd Bpd Bmd E2d kud Bcd Bud Btd+
    valueNum Λn Bpn Bpd Bmn Bmd E2n E2d kun kud Bcn Bcd Bun Bud Btn Btd*E1d

/-- The denominator of the bound of the window. -/
abbrev capDen (E1d Λd Bpd Bmd E2d kud Bcd Bud Btd : PTm n) : PTm n :=
  E1d*valueDen Λd Bpd Bmd E2d kud Bcd Bud Btd

/-! ### The bounds -/

/-- **The base germ from the two root sums**: `|G| ≤ E₂ + Bc + ku·(Bu + Bt)`. -/
theorem germ_bound (G C k Su St E2n E2d kun kud Bcn Bcd Bun Bud Btn Btd : PTm n)
    (hE2 : Γ ⊢[PRAAx] le one E2d) (hku : Γ ⊢[PRAAx] le one kud) (hBc : Γ ⊢[PRAAx] le one Bcd)
    (hBu : Γ ⊢[PRAAx] le one Bud) (hBt : Γ ⊢[PRAAx] le one Btd)
    (model : Γ ⊢[PRAAx] distanceBounded G (qsub C (qmul k (qsub Su St))) E2n E2d)
    (factorUpper : Γ ⊢[PRAAx] bounded k kun kud)
    (regular : Γ ⊢[PRAAx] bounded C Bcn Bcd)
    (untwisted : Γ ⊢[PRAAx] bounded Su Bun Bud) (twisted : Γ ⊢[PRAAx] bounded St Btn Btd) :
    Γ ⊢[PRAAx] bounded G (baseNum E2n E2d kun kud Bcn Bcd Bun Bud Btn Btd)
      (baseDen E2d kud Bcd Bud Btd) :=
  norm_from_distance G _ E2n E2d _ _ hE2 (by ipra_pos) model
    (bounded_difference C _ Bcn Bcd _ _ hBc (by ipra_pos) regular
      (bounded_product k _ kun kud _ _ hku (by ipra_pos) factorUpper
        (bounded_difference Su St Bun Bud Btn Btd hBu hBt untwisted twisted)))

/-- **The value of the model from the two root sums**:
`|lam·(G − (Hp − Hm))| ≤ Λ·(E₂ + Bc + ku·(Bu + Bt) + Bp + Bm)`. -/
theorem model_value_bound
    (G Hp Hm lam C k Su St Λn Λd Bpn Bpd Bmn Bmd E2n E2d kun kud Bcn Bcd Bun Bud Btn Btd : PTm n)
    (hΛ : Γ ⊢[PRAAx] le one Λd) (hBp : Γ ⊢[PRAAx] le one Bpd) (hBm : Γ ⊢[PRAAx] le one Bmd)
    (hE2 : Γ ⊢[PRAAx] le one E2d) (hku : Γ ⊢[PRAAx] le one kud) (hBc : Γ ⊢[PRAAx] le one Bcd)
    (hBu : Γ ⊢[PRAAx] le one Bud) (hBt : Γ ⊢[PRAAx] le one Btd)
    (lamUpper : Γ ⊢[PRAAx] bounded lam Λn Λd)
    (headPos : Γ ⊢[PRAAx] bounded Hp Bpn Bpd) (headNeg : Γ ⊢[PRAAx] bounded Hm Bmn Bmd)
    (model : Γ ⊢[PRAAx] distanceBounded G (qsub C (qmul k (qsub Su St))) E2n E2d)
    (factorUpper : Γ ⊢[PRAAx] bounded k kun kud)
    (regular : Γ ⊢[PRAAx] bounded C Bcn Bcd)
    (untwisted : Γ ⊢[PRAAx] bounded Su Bun Bud) (twisted : Γ ⊢[PRAAx] bounded St Btn Btd) :
    Γ ⊢[PRAAx] bounded (qmul lam (qsub G (qsub Hp Hm)))
      (valueNum Λn Bpn Bpd Bmn Bmd E2n E2d kun kud Bcn Bcd Bun Bud Btn Btd)
      (valueDen Λd Bpd Bmd E2d kud Bcd Bud Btd) :=
  bounded_product lam _ Λn Λd _ _ hΛ (by ipra_pos) lamUpper
    (bounded_difference G _ _ _ _ _ (by ipra_pos) (by ipra_pos)
      (germ_bound G C k Su St E2n E2d kun kud Bcn Bcd Bun Bud Btn Btd hE2 hku hBc hBu hBt model
        factorUpper regular untwisted twisted)
      (bounded_difference Hp Hm Bpn Bpd Bmn Bmd hBp hBm headPos headNeg))

/-- The denominator of the bound of the window is positive. -/
theorem cap_den_positive (E1d Λd Bpd Bmd E2d kud Bcd Bud Btd : PTm n)
    (hE1 : Γ ⊢[PRAAx] le one E1d) (hΛ : Γ ⊢[PRAAx] le one Λd) (hBp : Γ ⊢[PRAAx] le one Bpd)
    (hBm : Γ ⊢[PRAAx] le one Bmd) (hE2 : Γ ⊢[PRAAx] le one E2d) (hku : Γ ⊢[PRAAx] le one kud)
    (hBc : Γ ⊢[PRAAx] le one Bcd) (hBu : Γ ⊢[PRAAx] le one Bud) (hBt : Γ ⊢[PRAAx] le one Btd) :
    Γ ⊢[PRAAx] le one (capDen E1d Λd Bpd Bmd E2d kud Bcd Bud Btd) := by
  ipra_pos

/-- **The upper bound of the window from the two root sums.**
`|W| ≤ E₁ + Λ·(E₂ + Bc + ku·(Bu + Bt) + Bp + Bm)`. -/
theorem window_upper
    (W G Hp Hm lam C k Su St : PTm n)
    (E1n E1d Λn Λd Bpn Bpd Bmn Bmd E2n E2d kun kud Bcn Bcd Bun Bud Btn Btd : PTm n)
    (hE1 : Γ ⊢[PRAAx] le one E1d) (hΛ : Γ ⊢[PRAAx] le one Λd) (hBp : Γ ⊢[PRAAx] le one Bpd)
    (hBm : Γ ⊢[PRAAx] le one Bmd) (hE2 : Γ ⊢[PRAAx] le one E2d) (hku : Γ ⊢[PRAAx] le one kud)
    (hBc : Γ ⊢[PRAAx] le one Bcd) (hBu : Γ ⊢[PRAAx] le one Bud) (hBt : Γ ⊢[PRAAx] le one Btd)
    (agree : Γ ⊢[PRAAx] distanceBounded W (qmul lam (qsub G (qsub Hp Hm))) E1n E1d)
    (lamUpper : Γ ⊢[PRAAx] bounded lam Λn Λd)
    (headPos : Γ ⊢[PRAAx] bounded Hp Bpn Bpd) (headNeg : Γ ⊢[PRAAx] bounded Hm Bmn Bmd)
    (model : Γ ⊢[PRAAx] distanceBounded G (qsub C (qmul k (qsub Su St))) E2n E2d)
    (factorUpper : Γ ⊢[PRAAx] bounded k kun kud)
    (regular : Γ ⊢[PRAAx] bounded C Bcn Bcd)
    (untwisted : Γ ⊢[PRAAx] bounded Su Bun Bud) (twisted : Γ ⊢[PRAAx] bounded St Btn Btd) :
    Γ ⊢[PRAAx] bounded W
      (capNum E1n E1d Λn Λd Bpn Bpd Bmn Bmd E2n E2d kun kud Bcn Bcd Bun Bud Btn Btd)
      (capDen E1d Λd Bpd Bmd E2d kud Bcd Bud Btd) :=
  norm_from_distance W _ E1n E1d _ _ hE1 (by ipra_pos) agree
    (model_value_bound G Hp Hm lam C k Su St Λn Λd Bpn Bpd Bmn Bmd E2n E2d kun kud Bcn Bcd Bun Bud
      Btn Btd hΛ hBp hBm hE2 hku hBc hBu hBt lamUpper headPos headNeg model factorUpper regular
      untwisted twisted)

#print axioms germ_bound
#print axioms model_value_bound
#print axioms cap_den_positive
#print axioms window_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowTwoSidedAbstract

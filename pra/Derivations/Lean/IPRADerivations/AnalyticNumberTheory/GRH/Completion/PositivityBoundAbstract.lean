import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityBoundOrder
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# From positivity of the window to a one-sided bound of the untwisted root sum

## The reference argument

`Lib/Analytic/Landau.lean`, lines 217–256 (`IsPolar.landau`): `Ψ(s) = K/(s − β) − Φ(s)` and the
residue of `Ψ` at a real point has real part `≤ 0` (`−r(a)`, `r(a) ≥ 0`), while the transform of
the nonnegative density is `≥ 0` on the real axis to the right. In the finite model at a real
point `c` of `(β, 1)` this is the sign `−k`, `k > 0`, of the factor of the untwisted root sum.

## The finite form (arbitrary terms)

Values: `W` (window), `G` (the base germ), `Hp`, `Hm` (the two halves of the head), `lam` (the
anchor scalar), `C` (regular part), `k` (factor), `Su`, `St` (the two root sums). Hypotheses:

* `re W ≥ 0`, `|W − lam·(G − (Hp − Hm))| ≤ E₁`;
* `lam` nonnegative real with `|lam| ≥ ll/ld`, `ll ≥ 1`;
* `re Hp ≥ 0`, `|Hm| ≤ Bm`;
* `|G − (C − k·(Su − St))| ≤ E₂`, `k` nonnegative real with `|k| ≥ kl/kv`, `kl ≥ 1`, `|C| ≤ Bc`.

Then (`positivity_upper`)

    `re Su ≤ re St + (E₁·ld/ll + E₂ + Bc + Bm)·kv/kl`,

as `RationalValueBounds.upper (fstT Su) (fstT St) Num Den` with, for `E₁ = E1n/E1d` etc.,
`β = βn/βd = ((E2n·Bcd + Bcn·E2d)·Bmd + Bmn·E2d·Bcd)/(E2d·Bcd·Bmd)` (`= E₂ + Bc + Bm`),

    `Num = (E1n·ld·βd + βn·E1d·ll)·kv`,     `Den = E1d·ll·βd·kl`      (`upperNum`, `upperDen`).

Proof: `0 ≤ re W ≤ re(lam·F) + E₁`, `F = G − Hp + Hm`; `re(lam·F) = re F·re lam` and
`re lam ≥ ll/ld` give `0 ≤ re F + E₁·ld/ll` (`PositivityBoundOrder.upper_divide`);
`re F ≤ re(F + Hp)`; `|(F + Hp) − k·(St − Su)| = |(G − (C − k(Su − St))) + C + Hm| ≤ β`; hence
`0 ≤ re(k·(St − Su)) + E₁·ld/ll + β`, and division by `k` again. No upper bound of `lam` or `k` is
used, and nothing about `Hp` beyond the sign of its real part.

* `step_upper`: **the step hypothesis.** With `|St| ≤ Bt` and a nonnegative real step `h`,
  `|h| ≤ A/E`: `re(h·Su) ≤ (A/E)·(Bt + Num/Den)`, in the format
  `upper (fstT (qmul h Su)) (fstT qzero) Gn Gd` of `MarginStepTable.margin_step_near` /
  `log_bound_transfer` (`logR`), `Gn = (Num·Btd + Btn·Den)·A`, `Gd = Den·Btd·E`.

Not proved here: every displayed hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityBoundAbstract

open_ipra
open LeanProofs.IPRA.Analysis
open RationalValueBounds (upper upper_congr upper_triangle upper_of_radius)
open RationalArithmetic (represents)
open GaussianRationalHorner (qzero qadd qmul positive_product)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_sum)
open GaussianRationalLowerBounds (lower)
open GaussianPositiveRealArithmetic (sign positive)
open RealClusterSign (real_part_ceiling)
open RealClusterTest (axis_real_lower axis_product_real)
open PositivityBoundOrder (upper_of_sign upper_add_nonneg upper_divide upper_move upper_scale)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The real part of a difference. -/
theorem real_sub (x r : PTm n) :
    Γ ⊢[PRAAx] fstT (qsub x r) ≐
      RationalArithmetic.add (fstT x) (RationalArithmetic.negative (fstT r)) :=
  (fst_pair _ _).eqTrans (RationalAlgebra.add_congr (.eqRefl (fstT x))
    (fst_pair _ _ : Γ ⊢[PRAAx] fstT (qnegative r) ≐ RationalArithmetic.negative (fstT r)))

private theorem rearrange (G Hp Hm C k Su St : PTm n) :
    Γ ⊢[PRAAx] qadd (qadd (qsub G (qsub C (qmul k (qsub Su St)))) C) Hm ≐
      qsub (qadd (qsub G (qsub Hp Hm)) Hp) (qmul k (qsub St Su)) := by
  ipra_gauss_eq

/-- The numerator of `(E₁·ld/ll + E₂ + Bc + Bm)·kv/kl`. -/
abbrev upperNum (E1n E1d ll ld Bmn Bmd E2n E2d kv Bcn Bcd : PTm n) : PTm n :=
  (E1n*ld*(E2d*Bcd*Bmd) + ((E2n*Bcd+Bcn*E2d)*Bmd+Bmn*(E2d*Bcd))*(E1d*ll))*kv

/-- The denominator of `(E₁·ld/ll + E₂ + Bc + Bm)·kv/kl`. -/
abbrev upperDen (E1d ll Bmd E2d kl Bcd : PTm n) : PTm n := E1d*ll*(E2d*Bcd*Bmd)*kl

/-- **From positivity of the window to the one-sided bound of the untwisted root sum.**
`re Su ≤ re St + (E₁·ld/ll + E₂ + Bc + Bm)·kv/kl`. -/
theorem positivity_upper
    (W G Hp Hm lam C k Su St E1n E1d ll ld Bmn Bmd E2n E2d kl kv Bcn Bcd : PTm n)
    (hE1 : Γ ⊢[PRAAx] le one E1d) (hll : Γ ⊢[PRAAx] le one ll) (hld : Γ ⊢[PRAAx] le one ld)
    (hBm : Γ ⊢[PRAAx] le one Bmd) (hE2 : Γ ⊢[PRAAx] le one E2d) (hkl : Γ ⊢[PRAAx] le one kl)
    (hkv : Γ ⊢[PRAAx] le one kv) (hBc : Γ ⊢[PRAAx] le one Bcd)
    (window : Γ ⊢[PRAAx] sign (fstT W))
    (agree : Γ ⊢[PRAAx] distanceBounded W (qmul lam (qsub G (qsub Hp Hm))) E1n E1d)
    (lamPos : Γ ⊢[PRAAx] positive lam) (lamLower : Γ ⊢[PRAAx] lower lam ll ld)
    (headPos : Γ ⊢[PRAAx] sign (fstT Hp)) (headNeg : Γ ⊢[PRAAx] bounded Hm Bmn Bmd)
    (model : Γ ⊢[PRAAx] distanceBounded G (qsub C (qmul k (qsub Su St))) E2n E2d)
    (factorPos : Γ ⊢[PRAAx] positive k) (factorLower : Γ ⊢[PRAAx] lower k kl kv)
    (regular : Γ ⊢[PRAAx] bounded C Bcn Bcd) :
    Γ ⊢[PRAAx] upper (fstT Su) (fstT St)
      (upperNum E1n E1d ll ld Bmn Bmd E2n E2d kv Bcn Bcd) (upperDen E1d ll Bmd E2d kl Bcd) := by
  have hz : Γ ⊢[PRAAx] represents (fstT (qzero : PTm n)) (ZT.ofNat zero) one :=
    RationalGaussianRealPart.real_zero_represents one
  -- the window against the scaled value, and the division by the anchor scalar
  have s3 : Γ ⊢[PRAAx] upper (fstT (qzero : PTm n))
      (RationalArithmetic.multiply (fstT (qsub G (qsub Hp Hm))) (fstT lam)) E1n E1d :=
    upper_congr (.eqRefl _) (axis_product_real lam _ lamPos.andE₁) (by ipra_ring) (by ipra_ring)
      (upper_triangle _ _ _ zero one E1n E1d (upper_of_sign _ _ hz window)
        (upper_of_radius _ _ _ _
          (GaussianCoordinateRadius.coordinates W _ E1n E1d hE1 agree).andE₁))
  have u1 := upper_divide _ _ _ E1n E1d ll ld hz hll lamPos.andE₂
    (axis_real_lower lam ll ld hld lamPos lamLower) s3
  -- the positive half is dropped
  have u2 : Γ ⊢[PRAAx] upper (fstT (qsub G (qsub Hp Hm)))
      (fstT (qadd (qsub G (qsub Hp Hm)) Hp)) zero one :=
    upper_congr (.eqRefl _) (RationalGaussianRealPart.real_add _ Hp).eqSymm (.eqRefl _) (.eqRefl _)
      (upper_add_nonneg _ _ headPos)
  -- the model, the regular part and the negative half
  have h2c : Γ ⊢[PRAAx] le one (E2d*Bcd) := positive_product _ _ hE2 hBc
  have hβ : Γ ⊢[PRAAx] le one (E2d*Bcd*Bmd) := positive_product _ _ h2c hBm
  have b3 : Γ ⊢[PRAAx] bounded
      (qadd (qadd (qsub G (qsub C (qmul k (qsub Su St)))) C) Hm)
      ((E2n*Bcd+Bcn*E2d)*Bmd+Bmn*(E2d*Bcd)) (E2d*Bcd*Bmd) :=
    bounded_sum _ _ _ _ _ _ h2c hBm (bounded_sum _ _ _ _ _ _ hE2 hBc model regular) headNeg
  have d3 : Γ ⊢[PRAAx] distanceBounded (qadd (qsub G (qsub Hp Hm)) Hp) (qmul k (qsub St Su))
      ((E2n*Bcd+Bcn*E2d)*Bmd+Bmn*(E2d*Bcd)) (E2d*Bcd*Bmd) :=
    bound_congr (rearrange G Hp Hm C k Su St) (.eqRefl _) (.eqRefl _) b3
  have u3 := upper_of_radius _ _ _ _ (GaussianCoordinateRadius.coordinates _ _ _ _ hβ d3).andE₁
  -- the chain, and the division by the factor
  have u : Γ ⊢[PRAAx] upper (fstT (qzero : PTm n))
      (RationalArithmetic.multiply (fstT (qsub St Su)) (fstT k))
      (E1n*ld*(E2d*Bcd*Bmd) + ((E2n*Bcd+Bcn*E2d)*Bmd+Bmn*(E2d*Bcd))*(E1d*ll))
      (E1d*ll*(E2d*Bcd*Bmd)) :=
    upper_congr (.eqRefl _) (axis_product_real k _ factorPos.andE₁) (by ipra_ring) (by ipra_ring)
      (upper_triangle _ _ _ _ _ _ _ (upper_triangle _ _ _ _ _ _ _ u1 u2) u3)
  have v := upper_divide _ _ _ _ _ kl kv hz hkl factorPos.andE₂
    (axis_real_lower k kl kv hkv factorPos factorLower) u
  exact upper_move _ _ _ _ _ hz
    (upper_congr (.eqRefl _) (real_sub St Su) (.eqRefl _) (.eqRefl _) v)

/-- **The step hypothesis from a ceiling of the real part.** `re Su ≤ 0 + N/D` and a nonnegative
real step `h` with `|h| ≤ A/E` give `re(h·Su) ≤ 0 + (N·A)/(D·E)`. -/
theorem step_of_ceiling (h Su N D A E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hpos : Γ ⊢[PRAAx] positive h) (hh : Γ ⊢[PRAAx] bounded h A E)
    (up : Γ ⊢[PRAAx] upper (fstT Su) (fstT (qzero : PTm n)) N D) :
    Γ ⊢[PRAAx] upper (fstT (qmul h Su)) (fstT (qzero : PTm n)) (N*A) (D*E) :=
  upper_congr (axis_product_real h Su hpos.andE₁).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (upper_scale _ _ _ N D A E (RationalGaussianRealPart.real_zero_represents one) hpos.andE₂ up
      (real_part_ceiling h A E hE hh))

/-- **The step hypothesis.** `re Su ≤ re St + Num/Den`, `|St| ≤ Btn/Btd` and a nonnegative real
step `h` with `|h| ≤ A/E` give `re(h·Su) ≤ (A/E)·(Btn/Btd + Num/Den)`. -/
theorem step_upper (h Su St Num Den Btn Btd A E : PTm n)
    (hBt : Γ ⊢[PRAAx] le one Btd) (hE : Γ ⊢[PRAAx] le one E)
    (hpos : Γ ⊢[PRAAx] positive h) (hh : Γ ⊢[PRAAx] bounded h A E)
    (up : Γ ⊢[PRAAx] upper (fstT Su) (fstT St) Num Den)
    (twisted : Γ ⊢[PRAAx] bounded St Btn Btd) :
    Γ ⊢[PRAAx] upper (fstT (qmul h Su)) (fstT (qzero : PTm n))
      ((Num*Btd+Btn*Den)*A) (Den*Btd*E) :=
  step_of_ceiling h Su (Num*Btd+Btn*Den) (Den*Btd) A E hE hpos hh
    (upper_triangle _ _ _ Num Den Btn Btd up (real_part_ceiling St Btn Btd hBt twisted))

#print axioms positivity_upper
#print axioms step_of_ceiling
#print axioms step_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityBoundAbstract

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSignTest
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalRelativeTwoTerm
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra

/-!
# The finite model of the continued transform, with the formula of the reference proof

## The reference formula and its signs

`New/Reduction/Zeros/PrimeError.lean`:

* line 56, `logDerivMean`: `G_q(s) = (Σ_ψ (logDeriv E_{ψχ_K}(s) − logDeriv E_ψ(s)) − 1)/φ(q)`:
  TWISTED minus UNTWISTED, minus one, divided by `φ(q)`;
* lines 484–487, `isPolar_primeRemainder`: the transform of the remainder continues as
  `Φ(s) = F(s)/(s − 1)`, `F(s) = G_q(s)/s − c_q`, `c_q = re G_q(1)`; `F(1) = 0` (line 500), so
  there is no pole at `1`;
* lines 452–456, `tendsto_logDerivMean_residue`: for every constant `κ` and `ρ ≠ 0, 1` the residue
  of `(G_q(z)/z − κ)/(z − 1)` at `ρ` is `Σ_ψ (ord_ρ E_ψ − ord_ρ E_{ψχ_K})/φ(q)/(ρ(1 − ρ))`:
  UNTWISTED minus TWISTED, times `1/(φ(q)·ρ(1 − ρ))`.

`Lib/Analytic/Landau.lean`, line 229: `Ψ(s) = K/(s − β) − Φ(s)`; line 232: the residue of `Ψ` at
`ρ` is `−r(ρ)`.

## The finite model

For Gaussian rationals `K`, `b` (the point `β`), `κ`, `f` (the number `φ(q)`), a point `s` and two
values `Su`, `St` (the root sums `Σ_u 1/(s − r)`, `Σ_t 1/(s − r)` of the untwisted and of the
twisted list), with `1/z` the program `GaussianRationalReciprocal.reciprocal z`:

* `logMean f Su St = ((St − Su) − 1)·(1/f)`: the root-sum form of `G_q(s)`;
* `continued κ G s = (G·(1/s) − κ)·(1/(s − 1))`: `Φ(s)`;
* `referenceValue K b κ f Su St s = K·(1/(s − b)) − continued κ (logMean f Su St) s`: `Ψ(s)`;
* `referenceModel K b κ f Ru Rt s`: the same with `Su`, `St` the root sums of two lists at `s`;
* `factor f s = (1/f)·((1/s)·(1/(1 − s)))`: `c(s) = 1/(φ·s·(1 − s))`;
* `regular K b κ f s = K·(1/(s − b)) + (1/f)·((1/s)·(1/(s − 1))) + κ·(1/(s − 1))`:
  `C(s) = K/(s − β) + 1/(φ·s·(s − 1)) + κ/(s − 1)`;
* `weight f s = f·(s·(s − 1))`: the polynomial weight `φ·s·(s − 1)`.

Signs, against the reference lines: `−Φ(s) = −G/(s(s − 1)) + κ/(s − 1)` and
`−G/(s(s − 1)) = ((Su − St) + 1)/(φ·s(s − 1)) = 1/(φ·s(s − 1)) − (Su − St)/(φ·s(1 − s))`. So the
untwisted sum enters `Ψ` with the factor `−c(s)`, the twisted sum with `+c(s)`: an untwisted root
`ρ` has residue `−1/(φ·ρ(1 − ρ))` in `Ψ` (`−r(ρ)` of `Landau.lean` line 232 with
`r(ρ) = n_u(ρ)/(φ·ρ(1 − ρ))`, line 456 of `PrimeError.lean`).

## Results (arbitrary terms, arbitrary context)

* `reference_value_split`, `reference_model_split`:

      `referenceModel K b κ f Ru Rt s ≐ RealSignTest.modelAt (regular K b κ f s) (factor f s) Ru Rt s`,

  that is `Ψ(s) = C(s) − c(s)·(Σ_u − Σ_t)`, from the two equations `(s − 1)·(1/(s − 1)) ≐ 1` and
  `(1 − s)·(1/(1 − s)) ≐ 1` (`s ≠ 1`). The points `s = 0`, `s = β` and `f = 0` need no hypothesis:
  the reciprocals at these points occur in the same form on both sides.
  `reference_model_split_of_lower` takes `|s − 1| ≥ A/B` instead.
* `corrected_transform`: the form of `WindowBridgeSum` (module doc): with
  `D = s/(φ(s − 1)) + G`, `D/(s(s − 1)) − 1/(φ(s − 1)²) − C/(s − 1) = (G/s − C)/(s − 1)`, from
  `s·(1/s) ≐ 1`. The right side is `continued C G s`.
* `weighted_value`, `weighted_model`: from `f·(1/f) ≐ 1`, `s·(1/s) ≐ 1`, `(s − 1)·(1/(s − 1)) ≐ 1`,

      `weight f s · referenceModel K b κ f Ru Rt s
          ≐ (Σ_u − Σ_t) + 1 + f·(κ·s) + weight f s·(K·(1/(s − b)))`,

  with `Σ_u − Σ_t = ContourJoinAgreement.modelValue Ru Rt s`, the model row of the contour test,
  with coefficient `+1` and no factor.
* `pole_part`: `weight f s·(K·(1/(s − b))) ≐ f·K·(s + b − 1) + (f·K·(b·(b − 1)))·(1/(s − b))`,
  from `(s − b)·(1/(s − b)) ≐ 1`.
* `weighted_model_poles`: the two combined:

      `φ·s(s − 1)·Ψ(s) = (Σ_u − Σ_t) + [1 + φκ·s + φK·(s + β − 1)] + φK·β(β − 1)/(s − β)`.

* `weighted_model_reflected`: with the weight `φ·s·(1 − s)` of the residue formula the sign of
  the root sums is reversed: `f·(s·(1 − s))·Ψ(s) = (Σ_t − Σ_u) − 1 − f·(κ·s) + f·(s·(1 − s))·K/(s − b)`.

## The contour sum of the weighted model (statement, not proved here)

Around a rectangle whose sides avoid the roots and `β`, the terms of `weighted_model_poles` have
the following contour sums (normalised as in `ContourJoinPoleTest`):

* `Σ_u − Σ_t`: the difference `N_u − N_t` of the numbers of entries of `Ru`, `Rt` inside, a pure
  count: this is the model row of `ContourJoinAgreement.contour_pole_contradiction_pointwise`;
* the polynomial `1 + φκ·s + φK·(s + β − 1)` of degree one: zero (on a mesh: small, by
  `ContourWindowSmall.polynomial_rectangle_small`); it can be subtracted from the window table;
* `φK·β(β − 1)/(s − β)`: `φK·β(β − 1)` if `β` is inside, zero if `β` is outside (on a mesh: the
  exterior pole estimate of one root, scaled by `|φK·β(β − 1)|`).

The point `s = 1` contributes nothing for every `κ`: the weight cancels the factor `1/(s − 1)`, so
the weighted model has no pole at `1` whether or not `κ = G_q(1)`. The window side is then the
window germ times the weight table of `φ·s(s − 1)` (`ContourWindowWeighted.weighted_rectangle_small`).

Not proved here: the equations `z·(1/z) ≐ 1` are hypotheses (each follows from a lower bound by
`GaussianRationalLowerBounds.reciprocal_identity_of_lower`); nothing is proved about contour sums,
about the agreement of a window with the model, or about the lists `Ru`, `Rt`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ReferenceModelAlgebra

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (canonical qadd qmul)
open GaussianRationalMetric (qsub qnegative qnegative_canonical)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical qone)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalLowerBounds (lower lower_congr reciprocal_identity_of_lower)
open GaussianRationalDistanceOrder (reversed_difference)
open GaussianRationalRootLogDerivative (rootSum)
open ContourJoinAgreement (modelValue)
open RealSignTest (modelAt)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The terms -/

/-- `G = ((St − Su) − 1)/f`: the root-sum form of `logDerivMean`. -/
def logMean (f Su St : PTm n) : PTm n := qmul (qsub (qsub St Su) qone) (reciprocal f)

/-- `Φ(s) = (G/s − κ)/(s − 1)`. -/
def continued (κ G s : PTm n) : PTm n :=
  qmul (qsub (qmul G (reciprocal s)) κ) (reciprocal (qsub s qone))

/-- `Ψ(s) = K/(s − b) − Φ(s)` with `G` in root-sum form, for two values `Su`, `St`. -/
def referenceValue (K b κ f Su St s : PTm n) : PTm n :=
  qsub (qmul K (reciprocal (qsub s b))) (continued κ (logMean f Su St) s)

/-- `Ψ(s)` for two root lists: `Su`, `St` are the root sums of `Ru`, `Rt` at `s`. -/
def referenceModel (K b κ f Ru Rt s : PTm n) : PTm n :=
  referenceValue K b κ f (rootSum Ru (length Ru) s) (rootSum Rt (length Rt) s) s

/-- `c(s) = 1/(f·s·(1 − s))`. -/
def factor (f s : PTm n) : PTm n :=
  qmul (reciprocal f) (qmul (reciprocal s) (reciprocal (qsub qone s)))

/-- `C(s) = K/(s − b) + 1/(f·s·(s − 1)) + κ/(s − 1)`. -/
def regular (K b κ f s : PTm n) : PTm n :=
  qadd (qadd (qmul K (reciprocal (qsub s b)))
    (qmul (reciprocal f) (qmul (reciprocal s) (reciprocal (qsub s qone)))))
    (qmul κ (reciprocal (qsub s qone)))

/-- The polynomial weight `f·s·(s − 1)`. -/
def weight (f s : PTm n) : PTm n := qmul f (qmul s (qsub s qone))

ipra_subst logMean
ipra_subst continued
ipra_subst referenceValue
ipra_subst referenceModel [subst_length]
ipra_subst factor
ipra_subst regular
ipra_subst weight

/-! ### Reciprocals -/

/-- Two canonical inverses of one value are equal. -/
theorem inverse_unique (a u v : PTm n) (hu : Γ ⊢[PRAAx] canonical u)
    (hv : Γ ⊢[PRAAx] canonical v) (hU : Γ ⊢[PRAAx] qmul a u ≐ qone)
    (hV : Γ ⊢[PRAAx] qmul a v ≐ qone) : Γ ⊢[PRAAx] u ≐ v :=
  (qmul_one_right u hu).eqSymm.eqTrans ((qmul_congr (.eqRefl _) hV.eqSymm).eqTrans
    ((qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr ((qmul_commutative _ _).eqTrans hU) (.eqRefl _)).eqTrans
        ((qmul_commutative _ _).eqTrans (qmul_one_right v hv)))))

/-- `|−q| ≥ A/B` from `|q| ≥ A/B`. -/
theorem lower_negative (q A B : PTm n) (h : Γ ⊢[PRAAx] lower q A B) :
    Γ ⊢[PRAAx] lower (qnegative q) A B := by
  unfold lower at h ⊢
  exact RationalArgmin.rationalLE_congr (.eqRefl _)
    (GaussianRationalRelativeTwoTerm.norm_negative q).eqSymm h

/-- `|b − a| ≥ A/B` from `|a − b| ≥ A/B`. -/
theorem lower_reflect (a b A B : PTm n) (h : Γ ⊢[PRAAx] lower (qsub a b) A B) :
    Γ ⊢[PRAAx] lower (qsub b a) A B :=
  lower_congr (reversed_difference a b) (.eqRefl _) (.eqRefl _) (lower_negative _ _ _ h)

private theorem reflected_product (a b u : PTm n) :
    Γ ⊢[PRAAx] qmul (qsub b a) (qnegative u) ≐ qmul (qsub a b) u := by ipra_gauss_eq

/-- `1/(1 − s) ≐ −1/(s − 1)` when both reciprocals are inverses. -/
theorem reciprocal_reflect (s : PTm n)
    (h1 : Γ ⊢[PRAAx] qmul (qsub s qone) (reciprocal (qsub s qone)) ≐ qone)
    (h2 : Γ ⊢[PRAAx] qmul (qsub qone s) (reciprocal (qsub qone s)) ≐ qone) :
    Γ ⊢[PRAAx] reciprocal (qsub qone s) ≐ qnegative (reciprocal (qsub s qone)) :=
  inverse_unique (qsub qone s) _ _ (reciprocal_canonical _) (qnegative_canonical _) h2
    ((reflected_product s qone (reciprocal (qsub s qone))).eqTrans h1)

/-! ### The model as regular part minus factor times root sums -/

private theorem split_core (P Su St uf us um κ : PTm n) :
    Γ ⊢[PRAAx] qsub P (qmul (qsub (qmul (qmul (qsub (qsub St Su) qone) uf) us) κ) um) ≐
      qsub (qadd (qadd P (qmul uf (qmul us um))) (qmul κ um))
        (qmul (qmul uf (qmul us (qnegative um))) (qsub Su St)) := by ipra_gauss_eq

/-- **The reference formula, split**: `Ψ(s) = C(s) − c(s)·(Su − St)` for `s ≠ 1`. -/
theorem reference_value_split (K b κ f Su St s : PTm n)
    (h1 : Γ ⊢[PRAAx] qmul (qsub s qone) (reciprocal (qsub s qone)) ≐ qone)
    (h2 : Γ ⊢[PRAAx] qmul (qsub qone s) (reciprocal (qsub qone s)) ≐ qone) :
    Γ ⊢[PRAAx] referenceValue K b κ f Su St s ≐
      qsub (regular K b κ f s) (qmul (factor f s) (qsub Su St)) := by
  have hneg := reciprocal_reflect s h1 h2
  unfold referenceValue continued logMean regular factor
  exact (split_core (qmul K (reciprocal (qsub s b))) Su St (reciprocal f) (reciprocal s)
      (reciprocal (qsub s qone)) κ).eqTrans
    (qsub_congr (.eqRefl _)
      (qmul_congr (qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) hneg.eqSymm)) (.eqRefl _)))

/-- **The reference model is a model of the real sign test**: regular part `regular`, factor
`factor`, for `s ≠ 1`. -/
theorem reference_model_split (K b κ f Ru Rt s : PTm n)
    (h1 : Γ ⊢[PRAAx] qmul (qsub s qone) (reciprocal (qsub s qone)) ≐ qone)
    (h2 : Γ ⊢[PRAAx] qmul (qsub qone s) (reciprocal (qsub qone s)) ≐ qone) :
    Γ ⊢[PRAAx] referenceModel K b κ f Ru Rt s ≐
      modelAt (regular K b κ f s) (factor f s) Ru Rt s :=
  reference_value_split K b κ f _ _ s h1 h2

/-- The same from a lower bound `|s − 1| ≥ A/B`. -/
theorem reference_model_split_of_lower (K b κ f Ru Rt s A B : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (hB : Γ ⊢[PRAAx] le one B) (hl : Γ ⊢[PRAAx] lower (qsub s qone) A B) :
    Γ ⊢[PRAAx] referenceModel K b κ f Ru Rt s ≐
      modelAt (regular K b κ f s) (factor f s) Ru Rt s :=
  reference_model_split K b κ f Ru Rt s (reciprocal_identity_of_lower _ A B hA hB hl)
    (reciprocal_identity_of_lower _ A B hA hB (lower_reflect s qone A B hl))

/-! ### The corrected transform of `WindowBridgeSum` -/

private theorem transform_core (s G C uf us um : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub (qmul (qadd (qmul s (qmul uf um)) G) (qmul us um))
        (qmul uf (qmul um um))) (qmul C um) ≐
      qadd (qsub (qmul (qmul s us) (qmul uf (qmul um um))) (qmul uf (qmul um um)))
        (qmul (qsub (qmul G us) C) um) := by ipra_gauss_eq

private theorem transform_close (Y A um : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub (qmul qone Y) Y) (qmul A um) ≐ qmul A um := by ipra_gauss_eq

/-- **The corrected transform is the continued function.** With `D = s/(f(s − 1)) + G`:
`D/(s(s − 1)) − 1/(f(s − 1)²) − C/(s − 1) = (G/s − C)/(s − 1)`, for `s ≠ 0`. -/
theorem corrected_transform (f s G C : PTm n)
    (hs : Γ ⊢[PRAAx] qmul s (reciprocal s) ≐ qone) :
    Γ ⊢[PRAAx] qsub (qsub
        (qmul (qadd (qmul s (qmul (reciprocal f) (reciprocal (qsub s qone)))) G)
          (qmul (reciprocal s) (reciprocal (qsub s qone))))
        (qmul (reciprocal f) (qmul (reciprocal (qsub s qone)) (reciprocal (qsub s qone)))))
        (qmul C (reciprocal (qsub s qone))) ≐ continued C G s := by
  unfold continued
  exact (transform_core s G C (reciprocal f) (reciprocal s) (reciprocal (qsub s qone))).eqTrans
    ((qadd_congr (qsub_congr (qmul_congr hs (.eqRefl _)) (.eqRefl _)) (.eqRefl _)).eqTrans
      (transform_close _ _ _))

/-! ### The weighted model -/

private theorem weighted_core (f s P T κ uf us um : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul f (qmul s (qsub s qone)))
        (qsub P (qmul (qsub (qmul (qmul T uf) us) κ) um)) ≐
      qsub (qmul (qmul f (qmul s (qsub s qone))) P)
        (qsub (qmul (qmul (qmul f uf) (qmul (qmul s us) (qmul (qsub s qone) um))) T)
          (qmul (qmul f s) (qmul (qmul (qsub s qone) um) κ))) := by ipra_gauss_eq

private theorem weighted_close (X f s κ Su St : PTm n) :
    Γ ⊢[PRAAx] qsub X (qsub (qmul (qmul qone (qmul qone qone)) (qsub (qsub St Su) qone))
        (qmul (qmul f s) (qmul qone κ))) ≐
      qadd (qadd (qadd (qsub Su St) qone) (qmul f (qmul κ s))) X := by ipra_gauss_eq

/-- **The weighted reference formula**: `f·s(s − 1)·Ψ(s) = (Su − St) + 1 + f·κ·s +
f·s(s − 1)·K/(s − b)`, for `f ≠ 0`, `s ≠ 0`, `s ≠ 1`. -/
theorem weighted_value (K b κ f Su St s : PTm n)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (hs : Γ ⊢[PRAAx] qmul s (reciprocal s) ≐ qone)
    (h1 : Γ ⊢[PRAAx] qmul (qsub s qone) (reciprocal (qsub s qone)) ≐ qone) :
    Γ ⊢[PRAAx] qmul (weight f s) (referenceValue K b κ f Su St s) ≐
      qadd (qadd (qadd (qsub Su St) qone) (qmul f (qmul κ s)))
        (qmul (weight f s) (qmul K (reciprocal (qsub s b)))) := by
  unfold referenceValue continued logMean weight
  exact (weighted_core f s (qmul K (reciprocal (qsub s b))) (qsub (qsub St Su) qone) κ
      (reciprocal f) (reciprocal s) (reciprocal (qsub s qone))).eqTrans
    ((qsub_congr (.eqRefl _)
      (qsub_congr (qmul_congr (qmul_congr hf (qmul_congr hs h1)) (.eqRefl _))
        (qmul_congr (.eqRefl _) (qmul_congr h1 (.eqRefl _))))).eqTrans
      (weighted_close _ f s κ Su St))

/-- **The weighted reference model**: the weight `f·s(s − 1)` turns the model into the model row
`Σ_u − Σ_t` of the contour test plus `1 + f·κ·s` plus the weighted term of the point `b`. -/
theorem weighted_model (K b κ f Ru Rt s : PTm n)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (hs : Γ ⊢[PRAAx] qmul s (reciprocal s) ≐ qone)
    (h1 : Γ ⊢[PRAAx] qmul (qsub s qone) (reciprocal (qsub s qone)) ≐ qone) :
    Γ ⊢[PRAAx] qmul (weight f s) (referenceModel K b κ f Ru Rt s) ≐
      qadd (qadd (qadd (modelValue Ru Rt s) qone) (qmul f (qmul κ s)))
        (qmul (weight f s) (qmul K (reciprocal (qsub s b)))) :=
  weighted_value K b κ f _ _ s hf hs h1

private theorem pole_core (f s b K ub : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul f (qmul s (qsub s qone))) (qmul K ub) ≐
      qadd (qmul (qmul f K) (qmul (qmul (qsub s b) ub) (qsub (qadd s b) qone)))
        (qmul (qmul (qmul f K) (qmul b (qsub b qone))) ub) := by ipra_gauss_eq

private theorem pole_close (A Y Z : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul A (qmul qone Y)) Z ≐ qadd (qmul A Y) Z := by ipra_gauss_eq

/-- **The weighted term of the point `b`**: `f·s(s − 1)·K/(s − b) = f·K·(s + b − 1) +
f·K·b(b − 1)/(s − b)`, for `s ≠ b`: a polynomial of degree one and one simple pole. -/
theorem pole_part (f s b K : PTm n)
    (hb : Γ ⊢[PRAAx] qmul (qsub s b) (reciprocal (qsub s b)) ≐ qone) :
    Γ ⊢[PRAAx] qmul (weight f s) (qmul K (reciprocal (qsub s b))) ≐
      qadd (qmul (qmul f K) (qsub (qadd s b) qone))
        (qmul (qmul (qmul f K) (qmul b (qsub b qone))) (reciprocal (qsub s b))) := by
  unfold weight
  exact (pole_core f s b K (reciprocal (qsub s b))).eqTrans
    ((qadd_congr (qmul_congr (.eqRefl _) (qmul_congr hb (.eqRefl _))) (.eqRefl _)).eqTrans
      (pole_close _ _ _))

/-- **The weighted reference model with its poles displayed**:
`f·s(s − 1)·Ψ(s) = (Σ_u − Σ_t) + 1 + f·κ·s + f·K·(s + b − 1) + f·K·b(b − 1)/(s − b)`. -/
theorem weighted_model_poles (K b κ f Ru Rt s : PTm n)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (hs : Γ ⊢[PRAAx] qmul s (reciprocal s) ≐ qone)
    (h1 : Γ ⊢[PRAAx] qmul (qsub s qone) (reciprocal (qsub s qone)) ≐ qone)
    (hb : Γ ⊢[PRAAx] qmul (qsub s b) (reciprocal (qsub s b)) ≐ qone) :
    Γ ⊢[PRAAx] qmul (weight f s) (referenceModel K b κ f Ru Rt s) ≐
      qadd (qadd (qadd (modelValue Ru Rt s) qone) (qmul f (qmul κ s)))
        (qadd (qmul (qmul f K) (qsub (qadd s b) qone))
          (qmul (qmul (qmul f K) (qmul b (qsub b qone))) (reciprocal (qsub s b)))) :=
  (weighted_model K b κ f Ru Rt s hf hs h1).eqTrans (qadd_congr (.eqRefl _) (pole_part f s b K hb))

/-! ### The weight of the residue formula -/

private theorem reflected_weight (f s V : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul f (qmul s (qsub qone s))) V ≐
      qnegative (qmul (qmul f (qmul s (qsub s qone))) V) := by ipra_gauss_eq

private theorem reflected_close (f s κ Su St P : PTm n) :
    Γ ⊢[PRAAx] qnegative (qadd (qadd (qadd (qsub Su St) qone) (qmul f (qmul κ s)))
        (qmul (qmul f (qmul s (qsub s qone))) P)) ≐
      qadd (qsub (qsub (qsub St Su) qone) (qmul f (qmul κ s)))
        (qmul (qmul f (qmul s (qsub qone s))) P) := by ipra_gauss_eq

/-- **The weight `f·s(1 − s)` of the residue formula reverses the root sums**:
`f·s(1 − s)·Ψ(s) = (Σ_t − Σ_u) − 1 − f·κ·s + f·s(1 − s)·K/(s − b)`. -/
theorem weighted_model_reflected (K b κ f Ru Rt s : PTm n)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (hs : Γ ⊢[PRAAx] qmul s (reciprocal s) ≐ qone)
    (h1 : Γ ⊢[PRAAx] qmul (qsub s qone) (reciprocal (qsub s qone)) ≐ qone) :
    Γ ⊢[PRAAx] qmul (qmul f (qmul s (qsub qone s))) (referenceModel K b κ f Ru Rt s) ≐
      qadd (qsub (qsub (modelValue Rt Ru s) qone) (qmul f (qmul κ s)))
        (qmul (qmul f (qmul s (qsub qone s))) (qmul K (reciprocal (qsub s b)))) := by
  have w := weighted_model K b κ f Ru Rt s hf hs h1
  unfold weight at w
  exact (reflected_weight f s _).eqTrans
    ((RationalGaussianEmbedding.negative_congr w).eqTrans (reflected_close f s κ _ _ _))

#print axioms reference_model_split
#print axioms reference_model_split_of_lower
#print axioms corrected_transform
#print axioms weighted_model
#print axioms pole_part
#print axioms weighted_model_poles
#print axioms weighted_model_reflected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ReferenceModelAlgebra

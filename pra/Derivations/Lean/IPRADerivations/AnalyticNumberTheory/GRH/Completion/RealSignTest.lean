import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourJoinAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSignPositive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSignDominance
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The real sign test: the finite form of the exclusion of real poles

## The reference argument and its signs

`Lib/Analytic/Landau.lean`, `IsPolar.landau` (lines 217–256): `Φ` continues the transform of the
remainder and has at most simple poles with residues `r ρ`; `Ψ(s) = K/(s − β) − Φ(s)` (line 229)
continues the transform `F` of a positive measure, and its residue at `ρ` is `−r ρ` (line 232,
`Ψ_res`). `New/Reduction/Zeros/Criterion.lean`, lines 58–74: `r s = n(s)/φ(q₀)/(s(1 − s))`, with
`n(s)` the number of UNTWISTED zeros at `s`, and `re (r x) ≥ 0` at real `x > β` (`h_nonneg`). So at a
real point `a` the residue `c = −r a` of `Ψ` has `re c ≤ 0` (line 248, `res_nonpos`), while
`(x − a)·Ψ(x) = (x − a)·F(x) ≥ 0` for real `x > a` gives `c ≥ 0`
(`exists_Ioi_subset_integrableExpSet`, lines 194–199); hence `c = 0` (line 200).

## The finite model

At a real point `x`, the model of `Ψ(x)` is

    `modelAt C c Ru Rt x = C − c·(Σ_u 1/(x − r) − Σ_t 1/(x − r))`,

where `Σ_u`, `Σ_t` are the root sums of the untwisted and of the twisted list
(`ContourJoinAgreement.modelValue Ru Rt x`, the model row of the contour test), `C` is the regular
part (it contains `K/(x − β)`) and `c > 0` is the positive factor `1/(φ·x(1 − x))`, `β < x < 1`.
The untwisted sum enters with the sign MINUS: the term of an untwisted real root `a = Ru_k` is
`−c/(x − a)`, which is negative and of size `c/η` at `x = a + η`. This is `re c ≤ 0` of the
reference; the twisted sum enters with the sign plus.

## The test

`real_sign_contradiction` derives every formula from

* (a) a window value `X` that is nonnegative real (`GaussianPositiveRealArithmetic.positive X`, the
  form in which `positive_sum` returns a sum of positive terms): `F(x) ≥ 0`;
* (b) the agreement `|X − modelAt C c Ru Rt x| ≤ ε/T`, `|C| ≤ B/T`, and `c` nonnegative real with
  `cl/cv ≤ |c| ≤ cu/cv`;
* (c) the separation of the other untwisted roots, `|x − Ru_i| ≥ D/E` for `i ≠ k`
  (`RealSignDominance.separated`, with `η = 1/E` this is `D·η`), the dominant term
  `1/(x − Ru_k)` nonnegative real of size at least `E = 1/η`, and `|Σ_t 1/(x − r)| ≤ Bt/T`;
* (d) the budget `(ε + B)·cv·D + cu·N·E·T + cu·Bt·D < cl·E·T·D`, `N = length Ru`, which for
  `cl = cu` is `c·(1 − N/D)/η > B/T + c·Bt/T + ε/T`.

Proof: `X + c/(x − Ru_k)` differs from `X − modelAt` by `C − c·((Σ_u − Σ_t) − 1/(x − Ru_k))`, so its
norm is at most `ε/T + B/T + (cu/cv)·(N·E/D + Bt/T)`; both summands are nonnegative real, so the
same bound holds for `c/(x − Ru_k)` alone (`RealSignPositive.positive_summand_bounded`), against
its size `(cl/cv)·E`. No cap and no margin at the real root is used.

`real_sign_contradiction_at` is the same with the dominant term given as the equation
`1/(x − Ru_k) ≐ naturalPoint E` (the root `Ru_k` is real and `x = Ru_k + 1/E`).

Hypotheses: those listed, with `1 ≤ T`, `1 ≤ cv`, `1 ≤ D`, `1 ≤ E`, `k < length Ru`. None is proved
here: in particular the positivity of the window, the agreement of the window with the model at the
real point, the bound of the twisted sum (no twisted root near `x`) and the separation (produced by
`RealSignSearch` when it succeeds) are inputs.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSignTest

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexLogarithmRemainder (scale oneCode normSq normSq_scale normSq_one)
open GaussianRationalHorner (qadd qmul qmul_canonical positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_sum bounded_difference)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianPositiveRealArithmetic (positive positive_congr positive_multiply positive_natural)
open ContourJoinAgreement (modelValue)
open RealSignPositive (positive_summand_bounded bounded_lower_absurd)
open RealSignDominance (pole separated root_sum_near_pole)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The model of the continued function at the point `x`:
`C − c·(Σ_u 1/(x − r) − Σ_t 1/(x − r))`. -/
abbrev modelAt (C c Ru Rt x : PTm n) : PTm n := qsub C (qmul c (modelValue Ru Rt x))

private theorem regroup_sums (Su St P : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub Su P) St ≐ qsub (qsub Su St) P := by ipra_gauss_eq

private theorem regroup_model (C Z Y : PTm n) :
    Γ ⊢[PRAAx] qsub C (qsub Z Y) ≐ qadd (qsub C Z) Y := by ipra_gauss_eq

private theorem cancel_model (X M Y : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub X M) (qadd M Y) ≐ qadd X Y := by ipra_gauss_eq

/-- **The window plus the dominant term.** For abstract values: if `|X − (C − c·(Su − St))| ≤ ε/T`,
`|C| ≤ B/T`, `|c| ≤ cu/cv`, `|Su − P| ≤ A/D` and `|St| ≤ Bt/T`, then
`|X + c·P| ≤ ((ε + B)·cv·D + cu·A·T + cu·Bt·D)/(T·cv·D)`. -/
theorem window_plus_pole (X C c Su St P ε B Bt T cu cv A D : PTm n) (hT : Γ ⊢[PRAAx] le one T)
    (hcv : Γ ⊢[PRAAx] le one cv) (hD : Γ ⊢[PRAAx] le one D)
    (agree : Γ ⊢[PRAAx] distanceBounded X (qsub C (qmul c (qsub Su St))) ε T)
    (regular : Γ ⊢[PRAAx] bounded C B T) (factor : Γ ⊢[PRAAx] bounded c cu cv)
    (near : Γ ⊢[PRAAx] distanceBounded Su P A D) (twisted : Γ ⊢[PRAAx] bounded St Bt T) :
    Γ ⊢[PRAAx] bounded (qadd X (qmul c P)) ((ε+B)*(cv*D)+cu*A*T+cu*Bt*D) (T*(cv*D)) := by
  have hDT := positive_product D T hD hT
  have hcDT := positive_product cv (D*T) hcv hDT
  have hTcDT := positive_product T (cv*(D*T)) hT hcDT
  have b1 := bounded_difference (qsub Su P) St A D Bt T hD hT near twisted
  have b2 := bound_congr (regroup_sums Su St P) (.eqRefl _) (.eqRefl _) b1
  have b3 := bounded_product c (qsub (qsub Su St) P) cu cv (A*T+Bt*D) (D*T) hcv hDT factor b2
  have b4 := bound_congr (multiplication_difference c (qsub Su St) P).eqSymm (.eqRefl _) (.eqRefl _) b3
  have b5 := bounded_difference C (qsub (qmul c (qsub Su St)) (qmul c P)) B T
    (cu*(A*T+Bt*D)) (cv*(D*T)) hT hcDT regular b4
  have b6 := bound_congr (regroup_model C (qmul c (qsub Su St)) (qmul c P)) (.eqRefl _) (.eqRefl _) b5
  have b7 := bounded_sum (qsub X (qsub C (qmul c (qsub Su St))))
    (qadd (qsub C (qmul c (qsub Su St))) (qmul c P)) ε T
    (B*(cv*(D*T))+cu*(A*T+Bt*D)*T) (T*(cv*(D*T))) hT hTcDT agree b6
  have b8 := bound_congr (cancel_model X (qsub C (qmul c (qsub Su St))) (qmul c P)) (.eqRefl _)
    (.eqRefl _) b7
  exact bounded_radius_mono _ _ _ _ _ (positive_product T (T*(cv*(D*T))) hT hTcDT)
    (positive_product T (cv*D) hT (positive_product cv D hcv hD))
    (le_of_eq_add (d := zero) (by ipra_ring)) b8

/-- The natural point `E` has norm at least `E`. -/
theorem natural_point_lower (E : PTm n) : Γ ⊢[PRAAx] lower (naturalPoint E) E one := by
  have e : Γ ⊢[PRAAx] normSq (scale E oneCode) ≐ E*E*one :=
    (normSq_scale E oneCode).eqTrans (congrMul (.eqRefl _) normSq_one)
  exact lower_from_representation (naturalPoint E) (scale E oneCode) one E one (le_refl one)
    (le_refl one) (natural_point_represents E)
    (le_congr (by ipra_ring) ((congrMul (.eqRefl (one*one)) e).eqTrans (by ipra_ring)).eqSymm
      (le_refl (E*E)))

/-- **The real sign test.** A nonnegative real window value `X` cannot agree, at a real point `x`
just to the right of an untwisted real root `Ru_k`, with the model
`C − c·(Σ_u 1/(x − r) − Σ_t 1/(x − r))`, `c > 0`: the term `−c/(x − Ru_k)` of the root is negative
and larger than everything else. -/
theorem real_sign_contradiction (Ru Rt x k X C c ε B Bt T cu cl cv D E : PTm n) (φ : Fm PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hcv : Γ ⊢[PRAAx] le one cv) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le one E) (hk : Γ ⊢[PRAAx] lt k (length Ru))
    (window : Γ ⊢[PRAAx] positive X)
    (agree : Γ ⊢[PRAAx] distanceBounded X (modelAt C c Ru Rt x) ε T)
    (regular : Γ ⊢[PRAAx] bounded C B T)
    (factor : Γ ⊢[PRAAx] positive c) (factorUpper : Γ ⊢[PRAAx] bounded c cu cv)
    (factorLower : Γ ⊢[PRAAx] lower c cl cv)
    (sep : Γ ⊢[PRAAx] separated Ru (length Ru) x k D E)
    (dominant : Γ ⊢[PRAAx] positive (pole Ru x k))
    (size : Γ ⊢[PRAAx] lower (pole Ru x k) E one)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) x) Bt T)
    (budget : Γ ⊢[PRAAx] lt ((ε+B)*(cv*D)+cu*(length Ru*E)*T+cu*Bt*D) (cl*E*(T*D))) :
    Γ ⊢[PRAAx] φ := by
  have hden := positive_product T (cv*D) hT (positive_product cv D hcv hD)
  have total := window_plus_pole X C c (rootSum Ru (length Ru) x) (rootSum Rt (length Rt) x)
    (pole Ru x k) ε B Bt T cu cv (length Ru*E) D hT hcv hD agree regular factorUpper
    (root_sum_near_pole Ru (length Ru) x k D E hD hE hk sep) twisted
  have alone := positive_summand_bounded X (qmul c (pole Ru x k)) _ _
    (qmul_canonical c (pole Ru x k)) window (positive_multiply c (pole Ru x k) factor dominant)
    hden total
  have strict : Γ ⊢[PRAAx] lt (((ε+B)*(cv*D)+cu*(length Ru*E)*T+cu*Bt*D)*(cv*one))
      ((cl*E)*(T*(cv*D))) :=
    lt_congr (by ipra_ring) (by ipra_ring) (Order.mul_lt_mul_right hcv budget)
  exact bounded_lower_absurd (qmul c (pole Ru x k)) ((ε+B)*(cv*D)+cu*(length Ru*E)*T+cu*Bt*D)
    (T*(cv*D)) (cl*E) (cv*one) φ hden (positive_product cv one hcv (le_refl one)) alone
    (product_lower c (pole Ru x k) cl cv E one hcv (le_refl one) factorLower size) strict

/-- **The real sign test at `x = Ru_k + 1/E`.** The same, with the dominant term given by the
equation `1/(x − Ru_k) ≐ naturalPoint E`. -/
theorem real_sign_contradiction_at (Ru Rt x k X C c ε B Bt T cu cl cv D E : PTm n) (φ : Fm PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hcv : Γ ⊢[PRAAx] le one cv) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le one E) (hk : Γ ⊢[PRAAx] lt k (length Ru))
    (window : Γ ⊢[PRAAx] positive X)
    (agree : Γ ⊢[PRAAx] distanceBounded X (modelAt C c Ru Rt x) ε T)
    (regular : Γ ⊢[PRAAx] bounded C B T)
    (factor : Γ ⊢[PRAAx] positive c) (factorUpper : Γ ⊢[PRAAx] bounded c cu cv)
    (factorLower : Γ ⊢[PRAAx] lower c cl cv)
    (sep : Γ ⊢[PRAAx] separated Ru (length Ru) x k D E)
    (hη : Γ ⊢[PRAAx] pole Ru x k ≐ naturalPoint E)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) x) Bt T)
    (budget : Γ ⊢[PRAAx] lt ((ε+B)*(cv*D)+cu*(length Ru*E)*T+cu*Bt*D) (cl*E*(T*D))) :
    Γ ⊢[PRAAx] φ :=
  real_sign_contradiction Ru Rt x k X C c ε B Bt T cu cl cv D E φ hT hcv hD hE hk window agree
    regular factor factorUpper factorLower sep (positive_congr hη.eqSymm (positive_natural E))
    (lower_congr hη.eqSymm (.eqRefl _) (.eqRefl _) (natural_point_lower E)) twisted budget

#print axioms window_plus_pole
#print axioms real_sign_contradiction
#print axioms real_sign_contradiction_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSignTest

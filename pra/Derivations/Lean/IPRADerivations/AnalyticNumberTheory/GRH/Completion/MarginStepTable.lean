import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginStepTaylor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginStepLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SplitLogDerivScheduled
import IPRADerivations.Foundations.PowerTactics

/-!
# The margin step of a table: a one-sided bound of the logarithmic derivative

Let `S` be a coefficient table of length `d+1` (`d ≥ 1`), `x` a canonical point, `h` a step with
`|h| ≤ A/E`, and suppose the cap `|S(x + w)| ≤ M` on `|w| ≤ 1/Dc` with `2·Dc·A ≤ E`
(`MarginStepTaylor`). If

    `|S(x)| ≥ m/D`     and     `Re (h·S'(x)/S(x)) ≤ Gn/Gd ≤ 1`,

then (`margin_step`)

    `|S(x − h)| ≥ (m·(Gd − Gn)·E² − 8·Dc²·M·A²·D·Gd)/(D·Gd·E²)`,

that is `|S(x − h)| ≥ |S(x)|·(1 − Gn/Gd) − 8·Dc²·M·(A/E)²` with `m/D` in place of `|S(x)|`. Only an
UPPER bound of the REAL PART of `h·S'/S` is used (`RationalValueBounds.upper … (fstT qzero) Gn Gd`,
the format of `RealClusterSign.real_part_ceiling`); the two-sided form with `|S'/S| ≤ A` is
`LargeValueStep.step_lower`. The numerator is a truncated difference: when it vanishes the
statement is empty.

* `log_bound_transfer`: if `|q − Σ| ≤ Ee/Ek`, `|h| ≤ A/E` and `Re (h·Σ) ≤ Gn/Gd`, then
  `Re (h·q) ≤ (A·Ee·Gd + Gn·E·Ek)/(E·Ek·Gd)`.
* `margin_step_near`: `margin_step` with the hypothesis on `Re (h·Σ)` for any `Σ` within `Ee/Ek`
  of `S'(x)/S(x)`.
* `margin_step_split`: `Σ` the root sum of the split of `S`
  (`SplitLogDerivScheduled.budgeted_log_derivative`: `Ee/Ek = (2B + M₁·2B²)/2^p` given the margin
  `|S(x)| ≥ 1/B`, the slope `|S'(x)| ≤ M₁` and `2B ≤ 2^p`).

Not proved here (explicit hypotheses): the cap, the margin at `x`, the upper bound of the real
part, `Gn ≤ Gd`, `1 ≤ A`, `1 ≤ M` (so that the error numerator is positive), and in
`margin_step_split` the hypotheses of `budgeted_log_derivative`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginStepTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalValueBounds (upper upper_congr upper_triangle upper_of_radius)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (canonical evaluate qzero qmul)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianTaylorSplitCore (returnedRoots)
open GaussianTaylorSplitValueError (errorNumerator errorDenominator)
open GaussianReciprocalHorner (qmul_associative)
open ChartDictionaryAffine (centreCap)
open MarginStepTaylor (table_taylor_step)
open MarginStepLower (margin_after_error)
open SplitLogDerivScheduled (budgeted_log_derivative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "deriv" => GaussianRationalHornerDerivative.evaluate

/-- The numerator of the Taylor remainder is positive. -/
theorem remainder_positive (Dc M A : PTm n) (hDc : Γ ⊢[PRAAx] le one Dc)
    (hM : Γ ⊢[PRAAx] le one M) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le one (num 8*(Dc*Dc*M)*(A*A)) :=
  Common.one_le_mul _ _
    (Common.one_le_mul _ _ (by ipra_le!)
      (Common.one_le_mul _ _ (Common.one_le_mul _ _ hDc hDc) hM))
    (Common.one_le_mul _ _ hA hA)

/-- **The margin step.** `|S(x)| ≥ m/D` and `Re (h·S'(x)/S(x)) ≤ Gn/Gd ≤ 1` give
`|S(x − h)| ≥ (m·(Gd − Gn)·E² − 8·Dc²·M·A²·D·Gd)/(D·Gd·E²)`. -/
theorem margin_step (S d x h Dc A E M m D Gn Gd : PTm n)
    (hS : Γ ⊢[PRAAx] length S ≐ succ d) (hd : Γ ⊢[PRAAx] le one d)
    (hx : Γ ⊢[PRAAx] canonical x) (hDc : Γ ⊢[PRAAx] le one Dc) (hE : Γ ⊢[PRAAx] le one E)
    (hA : Γ ⊢[PRAAx] le one A) (hM : Γ ⊢[PRAAx] le one M)
    (hh : Γ ⊢[PRAAx] bounded h A E) (hhalf : Γ ⊢[PRAAx] le (two*(Dc*A)) E)
    (cap : Γ ⊢[PRAAx] centreCap S x one Dc M one)
    (hD : Γ ⊢[PRAAx] le one D) (hGd : Γ ⊢[PRAAx] le one Gd) (hG : Γ ⊢[PRAAx] le Gn Gd)
    (low : Γ ⊢[PRAAx] lower (evaluate S x) m D)
    (logb : Γ ⊢[PRAAx] upper (fstT (qmul h (quotient (deriv S x) (evaluate S x))))
      (fstT (qzero : PTm n)) Gn Gd) :
    Γ ⊢[PRAAx] lower (evaluate S (qsub x h))
      (monus (m * monus Gd Gn * (E*E)) (num 8*(Dc*Dc*M)*(A*A)*(D*Gd))) (D*Gd*(E*E)) :=
  margin_after_error (evaluate S x) (qmul h (deriv S x)) (evaluate S (qsub x h)) m D Gn Gd
    (num 8*(Dc*Dc*M)*(A*A)) (E*E) hD hGd hG (Common.one_le_mul _ _ hE hE)
    (remainder_positive Dc M A hDc hM hA) low
    (upper_congr (congrFst (qmul_associative h (deriv S x) (reciprocal (evaluate S x))).eqSymm)
      (.eqRefl _) (.eqRefl _) (.eqRefl _) logb)
    (table_taylor_step S d x h Dc A E M hS hd hx hDc hE hh hhalf cap)

/-- **Transfer of the one-sided bound.** `|q − T| ≤ Ee/Ek`, `|h| ≤ A/E` and `Re (h·T) ≤ Gn/Gd`
give `Re (h·q) ≤ (A·Ee·Gd + Gn·E·Ek)/(E·Ek·Gd)`. -/
theorem log_bound_transfer (h q T A E Ee Ek Gn Gd : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hEk : Γ ⊢[PRAAx] le one Ek) (hh : Γ ⊢[PRAAx] bounded h A E)
    (close : Γ ⊢[PRAAx] distanceBounded q T Ee Ek)
    (logR : Γ ⊢[PRAAx] upper (fstT (qmul h T)) (fstT (qzero : PTm n)) Gn Gd) :
    Γ ⊢[PRAAx] upper (fstT (qmul h q)) (fstT (qzero : PTm n))
      (A*Ee*Gd+Gn*(E*Ek)) (E*Ek*Gd) := by
  have d1 : Γ ⊢[PRAAx] distanceBounded (qmul h q) (qmul h T) (A*Ee) (E*Ek) :=
    bound_congr (GaussianRationalRoundedPower.multiplication_difference h q T).eqSymm (.eqRefl _)
      (.eqRefl _) (bounded_product h (qsub q T) A E Ee Ek hE hEk hh close)
  exact upper_triangle _ _ _ (A*Ee) (E*Ek) Gn Gd
    (upper_of_radius _ _ _ _
      (GaussianCoordinateRadius.coordinates _ _ (A*Ee) (E*Ek) (Common.one_le_mul _ _ hE hEk)
        d1).andE₁) logR

/-- **The margin step from a bound on a nearby sum.** `margin_step` with the hypothesis
`Re (h·T) ≤ Gn/Gd` for a `T` with `|S'(x)/S(x) − T| ≤ Ee/Ek`. -/
theorem margin_step_near (S d x h Dc A E M m D Gn Gd T Ee Ek : PTm n)
    (hS : Γ ⊢[PRAAx] length S ≐ succ d) (hd : Γ ⊢[PRAAx] le one d)
    (hx : Γ ⊢[PRAAx] canonical x) (hDc : Γ ⊢[PRAAx] le one Dc) (hE : Γ ⊢[PRAAx] le one E)
    (hA : Γ ⊢[PRAAx] le one A) (hM : Γ ⊢[PRAAx] le one M)
    (hh : Γ ⊢[PRAAx] bounded h A E) (hhalf : Γ ⊢[PRAAx] le (two*(Dc*A)) E)
    (cap : Γ ⊢[PRAAx] centreCap S x one Dc M one)
    (hD : Γ ⊢[PRAAx] le one D) (hGd : Γ ⊢[PRAAx] le one Gd) (hEk : Γ ⊢[PRAAx] le one Ek)
    (hG : Γ ⊢[PRAAx] le (A*Ee*Gd+Gn*(E*Ek)) (E*Ek*Gd))
    (low : Γ ⊢[PRAAx] lower (evaluate S x) m D)
    (close : Γ ⊢[PRAAx] distanceBounded (quotient (deriv S x) (evaluate S x)) T Ee Ek)
    (logR : Γ ⊢[PRAAx] upper (fstT (qmul h T)) (fstT (qzero : PTm n)) Gn Gd) :
    Γ ⊢[PRAAx] lower (evaluate S (qsub x h))
      (monus (m * monus (E*Ek*Gd) (A*Ee*Gd+Gn*(E*Ek)) * (E*E))
        (num 8*(Dc*Dc*M)*(A*A)*(D*(E*Ek*Gd)))) (D*(E*Ek*Gd)*(E*E)) :=
  margin_step S d x h Dc A E M m D (A*Ee*Gd+Gn*(E*Ek)) (E*Ek*Gd) hS hd hx hDc hE hA hM hh hhalf cap
    hD (Common.one_le_mul _ _ (Common.one_le_mul _ _ hE hEk) hGd) hG low
    (log_bound_transfer h _ T A E Ee Ek Gn Gd hE hEk hh close logR)

/-- **The margin step from the root sum of the split.** The hypothesis is an upper bound of
`Re (h·Σ_i 1/(x − R_i))` over the root list of the split of `S`; the closeness to `S'/S` is
`SplitLogDerivScheduled.budgeted_log_derivative`. -/
theorem margin_step_split (S bound t x h ρ p B M₁ Dc A E M m D Gn Gd : PTm n)
    (hS : Γ ⊢[PRAAx] length S ≐ succ bound) (hd : Γ ⊢[PRAAx] le one bound)
    (hs : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S bound ≐ one)
    (budget : Γ ⊢[PRAAx] le (errorNumerator S bound (succ ρ)*unit p)
      (one*errorDenominator S bound t))
    (hz : Γ ⊢[PRAAx] bounded x ρ one) (hB : Γ ⊢[PRAAx] le one B)
    (margin : Γ ⊢[PRAAx] lower (evaluate S x) one B)
    (slope : Γ ⊢[PRAAx] bounded (deriv S x) M₁ one)
    (small : Γ ⊢[PRAAx] le (two*B) (unit p))
    (hx : Γ ⊢[PRAAx] canonical x) (hDc : Γ ⊢[PRAAx] le one Dc) (hE : Γ ⊢[PRAAx] le one E)
    (hA : Γ ⊢[PRAAx] le one A) (hM : Γ ⊢[PRAAx] le one M)
    (hh : Γ ⊢[PRAAx] bounded h A E) (hhalf : Γ ⊢[PRAAx] le (two*(Dc*A)) E)
    (cap : Γ ⊢[PRAAx] centreCap S x one Dc M one)
    (hD : Γ ⊢[PRAAx] le one D) (hGd : Γ ⊢[PRAAx] le one Gd)
    (hG : Γ ⊢[PRAAx] le (A*(two*B+M₁*(two*B*B))*Gd+Gn*(E*unit p)) (E*unit p*Gd))
    (low : Γ ⊢[PRAAx] lower (evaluate S x) m D)
    (logR : Γ ⊢[PRAAx] upper
      (fstT (qmul h (rootSum (returnedRoots S bound t) (length (returnedRoots S bound t)) x)))
      (fstT (qzero : PTm n)) Gn Gd) :
    Γ ⊢[PRAAx] lower (evaluate S (qsub x h))
      (monus (m * monus (E*unit p*Gd) (A*(two*B+M₁*(two*B*B))*Gd+Gn*(E*unit p)) * (E*E))
        (num 8*(Dc*Dc*M)*(A*A)*(D*(E*unit p*Gd)))) (D*(E*unit p*Gd)*(E*E)) :=
  margin_step_near S bound x h Dc A E M m D Gn Gd _ (two*B+M₁*(two*B*B)) (unit p) hS hd hx hDc hE
    hA hM hh hhalf cap hD hGd (GaussianCoefficientNameBounds.unit_positive p) hG low
    (budgeted_log_derivative S bound t x ρ p B M₁ hS hs budget hz hB margin slope small) logR

#print axioms margin_step
#print axioms margin_step_near
#print axioms margin_step_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginStepTable

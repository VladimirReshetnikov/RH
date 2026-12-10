import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityBoundAbstract
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginStepTable

/-!
# The hypothesis of the margin step from the one-sided bound of the untwisted root sum

## The sign convention of the step

`MarginStepPropagation.meshStage`: the mesh moves to the left, `c(i+1) = c(i) − h`; the step
`MarginStepTable.margin_step` bounds `|S(x − h)|` from below by `|S(x)|·(1 − Gn/Gd) − …` and asks
an UPPER bound `Re (h·S'(x)/S(x)) ≤ Gn/Gd`. With a nonnegative real step `h` this is an upper
bound of `Re (S'/S)`, hence of `Re Σ_u`: the direction given by positivity
(`PositivityBoundAbstract.positivity_upper`: `re Σ_u ≤ re Σ_t + Num/Den`).

## Results (arbitrary terms)

With `G₀ = Btn/Btd + Num/Den` and `|h| ≤ A/E`: `stepNum/stepDen = (A/E)·G₀`,

    `stepNum = (Num·Btd + Btn·Den)·A`,     `stepDen = Den·Btd·E`.

* `step_hypothesis`: `re Σ_u(c) ≤ re Σ_t(c) + Num/Den`, `|Σ_t(c)| ≤ Btn/Btd`, `h` nonnegative real,
  `|h| ≤ A/E` give

      `upper (fstT (qmul h (rootSum Ru (length Ru) c))) (fstT qzero) stepNum stepDen`,

  the hypothesis `logR` of `MarginStepTable.margin_step_split` (for `Ru` the root list of the
  split of the table) and of `MarginStepTable.log_bound_transfer`;
* `step_log`: for any value `q` with `|q − Σ_u(c)| ≤ Ee/Ek` (for instance the logarithmic
  derivative of a table, `SplitLogDerivScheduled.budgeted_log_derivative`, or a sum of logarithmic
  derivatives of several tables against a concatenated root list):

      `upper (fstT (qmul h q)) (fstT qzero) (A·Ee·stepDen + stepNum·E·Ek) (E·Ek·stepDen)`,

  the format of `MarginStepPropagation.logStage` (with `q = S'(c)/S(c)`);
* `margin_step_positivity`: `MarginStepTable.margin_step_split` with `logR` discharged.

Not proved here: the one-sided bound `up` (from `PositivityBoundCentre`), the bound of the twisted
root sum (`PositivityBoundTwisted`), the hypotheses of the margin step, and the budget `hG`.
The untwisted list `Ru` of the model is the concatenation of the root lists of all the tables of
the level; `margin_step_split` is the case of ONE table whose split has the root list `Ru`; for a
family of tables the bound is consumed through `step_log` with `q` the sum of their logarithmic
derivatives.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityBoundStep

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalValueBounds (upper)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (canonical evaluate qzero qmul)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianPositiveRealArithmetic (positive)
open GaussianTaylorSplitCore (returnedRoots)
open GaussianTaylorSplitValueError (errorNumerator errorDenominator)
open ChartDictionaryAffine (centreCap)
open MarginStepTable (margin_step_split log_bound_transfer)
open PositivityBoundAbstract (step_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "deriv" => GaussianRationalHornerDerivative.evaluate

/-- The numerator of `(A/E)·(Btn/Btd + Num/Den)`. -/
abbrev stepNum (Num Den Btn Btd A : PTm n) : PTm n := (Num*Btd+Btn*Den)*A

/-- The denominator of `(A/E)·(Btn/Btd + Num/Den)`. -/
abbrev stepDen (Den Btd E : PTm n) : PTm n := Den*Btd*E

/-- **The step hypothesis for a root list.** -/
theorem step_hypothesis (h Ru Rt c Num Den Btn Btd A E : PTm n)
    (hBt : Γ ⊢[PRAAx] le one Btd) (hE : Γ ⊢[PRAAx] le one E)
    (hpos : Γ ⊢[PRAAx] positive h) (hh : Γ ⊢[PRAAx] bounded h A E)
    (up : Γ ⊢[PRAAx] upper (fstT (rootSum Ru (length Ru) c)) (fstT (rootSum Rt (length Rt) c))
      Num Den)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) c) Btn Btd) :
    Γ ⊢[PRAAx] upper (fstT (qmul h (rootSum Ru (length Ru) c))) (fstT (qzero : PTm n))
      (stepNum Num Den Btn Btd A) (stepDen Den Btd E) :=
  step_upper h _ _ Num Den Btn Btd A E hBt hE hpos hh up twisted

/-- **The step hypothesis for a value near the untwisted root sum**, in the format of
`MarginStepPropagation.logStage`. -/
theorem step_log (q h Ru Rt c Num Den Btn Btd A E Ee Ek : PTm n)
    (hBt : Γ ⊢[PRAAx] le one Btd) (hE : Γ ⊢[PRAAx] le one E) (hEk : Γ ⊢[PRAAx] le one Ek)
    (hpos : Γ ⊢[PRAAx] positive h) (hh : Γ ⊢[PRAAx] bounded h A E)
    (close : Γ ⊢[PRAAx] distanceBounded q (rootSum Ru (length Ru) c) Ee Ek)
    (up : Γ ⊢[PRAAx] upper (fstT (rootSum Ru (length Ru) c)) (fstT (rootSum Rt (length Rt) c))
      Num Den)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) c) Btn Btd) :
    Γ ⊢[PRAAx] upper (fstT (qmul h q)) (fstT (qzero : PTm n))
      (A*Ee*stepDen Den Btd E+stepNum Num Den Btn Btd A*(E*Ek)) (E*Ek*stepDen Den Btd E) :=
  log_bound_transfer h q _ A E Ee Ek _ _ hE hEk hh close
    (step_hypothesis h Ru Rt c Num Den Btn Btd A E hBt hE hpos hh up twisted)

/-- **The margin step of a table from positivity**: `MarginStepTable.margin_step_split` with the
upper bound of `Re (h·Σ_i 1/(x − R_i))` supplied by `step_hypothesis`. -/
theorem margin_step_positivity (S bound t x h ρ p B M₁ Dc A E M m D Rt Num Den Btn Btd : PTm n)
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
    (hD : Γ ⊢[PRAAx] le one D)
    (hDen : Γ ⊢[PRAAx] le one Den) (hBt : Γ ⊢[PRAAx] le one Btd)
    (hG : Γ ⊢[PRAAx] le
      (A*(two*B+M₁*(two*B*B))*stepDen Den Btd E+stepNum Num Den Btn Btd A*(E*unit p))
      (E*unit p*stepDen Den Btd E))
    (low : Γ ⊢[PRAAx] lower (evaluate S x) m D)
    (hpos : Γ ⊢[PRAAx] positive h)
    (up : Γ ⊢[PRAAx] upper
      (fstT (rootSum (returnedRoots S bound t) (length (returnedRoots S bound t)) x))
      (fstT (rootSum Rt (length Rt) x)) Num Den)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) x) Btn Btd) :
    Γ ⊢[PRAAx] lower (evaluate S (qsub x h))
      (monus (m * monus (E*unit p*stepDen Den Btd E)
          (A*(two*B+M₁*(two*B*B))*stepDen Den Btd E+stepNum Num Den Btn Btd A*(E*unit p)) * (E*E))
        (num 8*(Dc*Dc*M)*(A*A)*(D*(E*unit p*stepDen Den Btd E))))
      (D*(E*unit p*stepDen Den Btd E)*(E*E)) :=
  margin_step_split S bound t x h ρ p B M₁ Dc A E M m D (stepNum Num Den Btn Btd A)
    (stepDen Den Btd E) hS hd hs budget hz hB margin slope small hx hDc hE hA hM hh hhalf cap hD
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hDen hBt) hE) hG low
    (step_hypothesis h _ Rt x Num Den Btn Btd A E hBt hE hpos hh up twisted)

#print axioms step_hypothesis
#print axioms step_log
#print axioms margin_step_positivity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityBoundStep

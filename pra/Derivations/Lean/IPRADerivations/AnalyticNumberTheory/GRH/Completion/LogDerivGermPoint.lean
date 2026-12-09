import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerModelQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLaplaceCauchyDiskCaps

/-!
# The germ of a logarithmic derivative at one point

Let `P` be a coefficient table of length `d+1` with `d ≥ 1` (a polynomial of degree at most `d`,
coefficients in descending order), `P'` its Horner derivative
(`GaussianRationalHornerDerivative.evaluate`), `r₀` a Gaussian rational and `K` a cap. The germ
table

    germTable P d K r₀ = (derivativeTable P d)·(reciprocalTable P d K r₀)

is the product of the table of `P'` and the truncated geometric series of `1/P` about the value
`1/r₀` (`PrimeWindowTowerModelReciprocal`); its value at `z` is `P'(z)·r₀·Σ_{m ≤ K} (1 - P(z) r₀)^m`.
It has length `germDegree d K + 1` with `germDegree d K = (d-1) + K·d`, and canonical coefficients
in the format `PrimeRemainderLaplaceCauchyDiskCaps.canonicalCoefficients` of the germs of the finite
continuation (`germ_length`, `germ_coefficients`).

`logGerm P d K` is the germ table with `r₀ = 1/P(0)`, the reciprocal of the value at the centre.

* `point_error`: at a point `z` with `|P(z)| ≥ 1/G`, `|1 - P(z) r₀| ≤ 1/2` and `|P'(z)| ≤ C`,

      |P'(z)/P(z) - germTable(z)| ≤ C·G/2^(K+1).

* `centred_guard`, `centred_error`: with the margin `|P(0)| ≥ 1/D` at the centre and an increment
  `|P(z) - P(0)| ≤ A/B` with `2·A·D ≤ B`, the point `z` has `|P(z)| ≥ 1/(2D)` and

      |P'(z)/P(z) - logGerm(z)| ≤ C·(2D)/2^(K+1)   if `|P'(z)| ≤ C`.

The margin `|P(0)| ≥ 1/D` is the input that encodes zero-freeness of `P` near the centre: together
with the increment bound it keeps `P(z)` in the disk of radius `|P(0)|/2` about `P(0)`, so the
geometric series converges and `P` has no zero near the centre.

Not proved here: the increment bound and the derivative cap at `z` are hypotheses of
`centred_error` (they are derived from a cap of `P` on a larger disk in `LogDerivGermCauchy`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LogDerivGermPoint

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical evaluate positive_product qmul qzero)
open GaussianRationalLowerBounds (lower inverse_bound)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPolynomialProduct (product product_evaluation product_length product_canonical)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr canonical_coefficient_at)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeWindowTowerModelDefect (defect_of_increment lower_of_defect)
open PrimeWindowTowerModelDerivative (derivativeTable derivative_table_evaluation
  derivative_table_length)
open PrimeWindowTowerModelReciprocal (reciprocalTable reciprocal_table_error
  reciprocal_table_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The tables -/

/-- The table of `P'(X)·r₀·Σ_{m ≤ K} (1 - P(X)·r₀)^m`. -/
def germTable (P d K r₀ : PTm n) : PTm n :=
  product (derivativeTable P d) (reciprocalTable P d K r₀) (pred d) (K*d)

/-- The degree of the germ table. -/
def germDegree (d K : PTm n) : PTm n := pred d+K*d

/-- The value of `P` at the centre `z = 0`. -/
def centre (P : PTm n) : PTm n := evaluate P qzero

/-- The germ table expanded about the reciprocal of the value at the centre. -/
def logGerm (P d K : PTm n) : PTm n := germTable P d K (reciprocal (centre P))

ipra_subst germTable
ipra_subst germDegree
ipra_subst centre
ipra_subst logGerm

theorem germ_length (P d K r₀ : PTm n) :
    Γ ⊢[PRAAx] length (germTable P d K r₀) ≐ succ (germDegree d K) :=
  product_length _ _ _ _

/-- A table of length `N+1` whose stored entries are canonical has canonical coefficients in the
format of the germs. -/
theorem coefficients_of_list (C N : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ N)
    (h : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients C) :
    Γ ⊢[PRAAx] canonicalCoefficients C N (succ N) := by
  unfold canonicalCoefficients
  ipra_enter [hj] with [hC,h] using [subst_length,
    GaussianRationalSyntheticDivision.subst_canonicalCoefficients]
  exact canonical_coefficient_at _ _ h
    (lt_congr (.eqRefl _) hC.eqSymm (Order.lt_succ_of_le (Common.monus_le_self _ _)))

theorem germ_coefficients (P d K r₀ : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (germTable P d K r₀) (germDegree d K)
      (succ (germDegree d K)) :=
  coefficients_of_list _ _ (germ_length P d K r₀) (product_canonical _ _ _ _)

/-- **The value of the germ table.** -/
theorem germ_evaluation (P d K r₀ z : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] evaluate (germTable P d K r₀) z ≐
      qmul (GaussianRationalHornerDerivative.evaluate P z) (evaluate (reciprocalTable P d K r₀) z) := by
  have hDT : Γ ⊢[PRAAx] length (derivativeTable P d) ≐ succ (pred d) :=
    (derivative_table_length P d).eqTrans (Common.pos_of_one_le hd)
  exact (product_evaluation _ _ (pred d) (K*d) z hDT (reciprocal_table_length P d K r₀)).eqTrans
    (qmul_congr (derivative_table_evaluation P d z hP) (.eqRefl _))

/-! ## The error at one point -/

/-- **The error of the germ table.** At a point `z` with `|P(z)| ≥ 1/G`, `|1 - P(z)·r₀| ≤ 1/2`
and `|P'(z)| ≤ C`, the value of the germ table is within `C·G/2^(K+1)` of `P'(z)/P(z)`. -/
theorem point_error (P d K r₀ z G C : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) (hG : Γ ⊢[PRAAx] le one G)
    (guard : Γ ⊢[PRAAx] lower (evaluate P z) one G)
    (small : Γ ⊢[PRAAx] bounded (qsub GaussianRationalReciprocal.qone (qmul (evaluate P z) r₀)) one two)
    (slope : Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate P z) C one) :
    Γ ⊢[PRAAx] distanceBounded
      (quotient (GaussianRationalHornerDerivative.evaluate P z) (evaluate P z))
      (evaluate (germTable P d K r₀) z) (C*G) (unit (succ K)) :=
  distance_congr (.eqRefl _) (germ_evaluation P d K r₀ z hP hd).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one (unit_positive (succ K)) slope
      (reciprocal_table_error P d K r₀ z G hP hG guard small))

/-- **The guard from the margin at the centre.** If `|P(0)| ≥ 1/D` and `|P(z) - P(0)| ≤ A/B` with
`2·A·D ≤ B`, then `|1 - P(z)/P(0)| ≤ 1/2` and `|P(z)| ≥ 1/(2D)`. -/
theorem centred_small (P z D A B : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (margin : Γ ⊢[PRAAx] lower (centre P) one D)
    (inc : Γ ⊢[PRAAx] distanceBounded (evaluate P z) (centre P) A B)
    (pay : Γ ⊢[PRAAx] le (two*(A*D)) B) :
    Γ ⊢[PRAAx] bounded (qsub GaussianRationalReciprocal.qone
      (qmul (evaluate P z) (reciprocal (centre P)))) one two :=
  defect_of_increment (evaluate P z) (centre P) D A B hD hB margin inc pay

theorem centred_guard (P z D A B : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (margin : Γ ⊢[PRAAx] lower (centre P) one D)
    (inc : Γ ⊢[PRAAx] distanceBounded (evaluate P z) (centre P) A B)
    (pay : Γ ⊢[PRAAx] le (two*(A*D)) B) :
    Γ ⊢[PRAAx] lower (evaluate P z) one (two*D) :=
  lower_of_defect (evaluate P z) (reciprocal (centre P)) D hD
    (centred_small P z D A B hD hB margin inc pay)
    (inverse_bound (centre P) one D (le_refl one) hD margin)

/-- **The error of the centred germ.** With the margin `|P(0)| ≥ 1/D`, an increment
`|P(z) - P(0)| ≤ A/B` with `2·A·D ≤ B` and `|P'(z)| ≤ C`, the value of `logGerm P d K` at `z` is
within `C·(2D)/2^(K+1)` of `P'(z)/P(z)`. -/
theorem centred_error (P d K z D A B C : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (margin : Γ ⊢[PRAAx] lower (centre P) one D)
    (inc : Γ ⊢[PRAAx] distanceBounded (evaluate P z) (centre P) A B)
    (pay : Γ ⊢[PRAAx] le (two*(A*D)) B)
    (slope : Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate P z) C one) :
    Γ ⊢[PRAAx] distanceBounded
      (quotient (GaussianRationalHornerDerivative.evaluate P z) (evaluate P z))
      (evaluate (logGerm P d K) z) (C*(two*D)) (unit (succ K)) :=
  point_error P d K (reciprocal (centre P)) z (two*D) C hP hd
    (positive_product two D Common.one_le_two hD)
    (centred_guard P z D A B hD hB margin inc pay)
    (centred_small P z D A B hD hB margin inc pay) slope

#print axioms germ_coefficients
#print axioms point_error
#print axioms centred_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LogDerivGermPoint

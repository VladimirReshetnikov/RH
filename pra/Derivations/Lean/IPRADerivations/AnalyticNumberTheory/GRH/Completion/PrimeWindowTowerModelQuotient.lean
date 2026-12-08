import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerModelDefect
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerModelDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerNewmanFunction
import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProduct

/-!
# A polynomial model of the negative logarithmic derivative of a stored polynomial

For a coefficient table `V` of length `d+1` with `d ≥ 1`, a Gaussian rational `r₀` and a cap `K`,

    logTable V d K r₀ = -(derivativeTable V d)·(reciprocalTable V d K r₀)

is a coefficient table of length `d + K·d` with value `-V'(z)·r₀·Σ_{m ≤ K} (1 - V(z)·r₀)^m`
(`log_table_evaluation`).

* `log_table_error`: at a point `z` with `|V(z)| ≥ 1/G`, `|1 - V(z)·r₀| ≤ 1/2` and `|V'(z)| ≤ C`,

      |-V'(z)/V(z) - evaluate (logTable V d K r₀) z| ≤ C·G/2^(K+1).

* `characterTable q o J k K`: the model for the scheduled table of a nonprincipal ordinal, with
  `r₀` the reciprocal of the value at the pole `c = centeredVertex J one zero one zero`.
  `character_table_error`: for every canonical `z` with `|z - c| ≤ 1/R`,
  `R ≥ scheduledRadius (M^e) N`, the model is within `2·N·derivativeCap(M^e)/2^(K+1)` of
  `logDerivative (M^e) o J k z`.
* `principalTable M J k' K`: the model for the principal source. `principal_table_error`: for
  every canonical `z` with `|z - c| ≤ 1/R`, `R ≥ principalRadius M J`, the model is within
  `16·M·derivativeCap M J/2^(K+1)` of `-G'(z)/G(z)`.

The error bounds do not depend on the stages of the tables.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_right)
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianRationalCoefficientScaling (evaluation_linearity scaled scaled_length)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den)
open GaussianRationalHorner (canonical evaluate positive_product qmul qmul_canonical)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalPolynomialProduct (product product_evaluation product_length)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bounded_negative qone reciprocal)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeRemainderPrincipalRealLogDerivative (poleDenominator)
open PrimeWindowNearOneDerivativeBound (inverseRadius)
open PrimeWindowTowerCharactersSum (logDerivative)
open PrimeWindowTowerGuard (guardStage guardThreshold)
open PrimeWindowTowerModelDefect
open PrimeWindowTowerModelDerivative (derivativeTable derivative_table_evaluation
  derivative_table_length)
open PrimeWindowTowerModelReciprocal (reciprocalTable reciprocal_table_error
  reciprocal_table_length)
open PrincipalTaylorSplit (source source_length)
open QuadraticRightBoxGrid (centeredVertex)
open QuadraticTaylorSplit (horizon)
open QuarticTaylorBudgets (coefficientPrecisionFor termCountFor termCountFor_positive)
open RetainedTaylorEvaluationName (clock)
open RetainedTaylorHornerRefinement (tableAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The table -/

/-- The table of `-V'(X)·r₀·Σ_{m ≤ K} (1 - V(X)·r₀)^m`. -/
def logTable (V d K r₀ : PTm n) : PTm n :=
  scaled (product (derivativeTable V d) (reciprocalTable V d K r₀) (pred d) (K*d))
    (qnegative qone)

ipra_subst logTable

theorem log_table_length (V d K r₀ : PTm n) :
    Γ ⊢[PRAAx] length (logTable V d K r₀) ≐ succ (pred d+K*d) :=
  (scaled_length _ _).eqTrans (product_length _ _ _ _)

/-- **The value of the model.** -/
theorem log_table_evaluation (V d K r₀ z : PTm n) (hV : Γ ⊢[PRAAx] length V ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] evaluate (logTable V d K r₀) z ≐
      qmul (qnegative (GaussianRationalHornerDerivative.evaluate V z))
        (evaluate (reciprocalTable V d K r₀) z) := by
  let T := evaluate (derivativeTable V d) z
  let Q := evaluate (reciprocalTable V d K r₀) z
  have hP : Γ ⊢[PRAAx] length (derivativeTable V d) ≐ succ (pred d) :=
    (derivative_table_length V d).eqTrans (Common.pos_of_one_le hd)
  have value := product_evaluation (derivativeTable V d) (reciprocalTable V d K r₀) (pred d)
    (K*d) z hP (reciprocal_table_length V d K r₀)
  have unitFactor : Γ ⊢[PRAAx] qmul qone (qmul T Q) ≐ qmul T Q :=
    (qmul_commutative qone _).eqTrans (qmul_one_right _ (qmul_canonical T Q))
  exact (evaluation_linearity _ (qnegative qone) z).eqTrans
    ((qmul_congr (.eqRefl _) value).eqTrans
      ((negative_product qone (qmul T Q)).eqSymm.eqTrans
        ((negative_congr unitFactor).eqTrans
          ((negative_product T Q).eqTrans
            (qmul_congr (negative_congr (derivative_table_evaluation V d z hV)) (.eqRefl Q))))))

/-- **The error of the model.** At a point `z` with `|V(z)| ≥ 1/G`, `|1 - V(z)·r₀| ≤ 1/2` and
`|V'(z)| ≤ C`, the value of the model is within `C·G/2^(K+1)` of `-V'(z)/V(z)`. -/
theorem log_table_error (V d K r₀ z G C : PTm n) (hV : Γ ⊢[PRAAx] length V ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) (hG : Γ ⊢[PRAAx] le one G)
    (guard : Γ ⊢[PRAAx] lower (evaluate V z) one G)
    (small : Γ ⊢[PRAAx] bounded (qsub qone (qmul (evaluate V z) r₀)) one two)
    (slope : Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate V z) C one) :
    Γ ⊢[PRAAx] distanceBounded
      (quotient (qnegative (GaussianRationalHornerDerivative.evaluate V z)) (evaluate V z))
      (evaluate (logTable V d K r₀) z) (C*G) (unit (succ K)) :=
  distance_congr (.eqRefl _) (log_table_evaluation V d K r₀ z hV hd).eqSymm (.eqRefl _)
    (.eqRefl _)
    (distance_mul_left_one (unit_positive (succ K))
      (bounded_negative _ C one (le_refl one) slope)
      (reciprocal_table_error V d K r₀ z G hV hG guard small))

/-! ## The nonprincipal tables -/

/-- The model of `-V'/V` for the scheduled table of the ordinal `o` of the level `q`, expanded
about the pole. -/
def characterTable (q o J k K : PTm n) : PTm n :=
  logTable (tableAt q o J k (coefficientPrecisionFor q J k)) (horizon q J k) K
    (reciprocal (evaluate (tableAt q o J k (coefficientPrecisionFor q J k))
      (centeredVertex J one zero one zero)))

ipra_subst characterTable [QuadraticTaylorSplit.horizon,ChangedLevelGridMesh.subst_centeredVertex]

theorem scheduled_table_length (q o J k : PTm n) :
    Γ ⊢[PRAAx] length (tableAt q o J k (coefficientPrecisionFor q J k)) ≐
      succ (horizon q J k) :=
  (RetainedTaylorDegreeRefinement.table_length q o J k _).eqTrans
    (Common.pos_of_one_le (termCountFor_positive q J k))

theorem character_table_length (q o J k K : PTm n) :
    Γ ⊢[PRAAx] length (characterTable q o J k K) ≐
      succ (pred (horizon q J k)+K*horizon q J k) :=
  log_table_length _ _ _ _

/-- **The error of the model of a nonprincipal logarithmic derivative.** For every canonical `z`
with `|z - c| ≤ 1/R`, where `R ≥ scheduledRadius (M^e) N`, the model is within
`derivativeCap(M^e)·2·N/2^(K+1)` of `logDerivative (M^e) o J k z`. -/
theorem character_table_error (M A e o J k N R K z : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M e)))
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (hk : Γ ⊢[PRAAx] le (guardStage M e o J one) k)
    (hk0 : Γ ⊢[PRAAx] le (clock zero) k)
    (hz : Γ ⊢[PRAAx] canonical z)
    (hR : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N) R)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one R) :
    Γ ⊢[PRAAx] distanceBounded (logDerivative (pw M e) o J k z)
      (evaluate (characterTable (pw M e) o J k K) z)
      (PrimeWindowNearOneDerivativeBound.derivativeCap (pw M e)*(two*N)) (unit (succ K)) := by
  let q := pw M e
  have hN1 : Γ ⊢[PRAAx] le one N :=
    le_trans (Common.one_le_succ _) (le_trans (maximum_right _ _) hN)
  have hq : Γ ⊢[PRAAx] le one q := pw_one_le (le_of_lt hM) e
  have hRad : Γ ⊢[PRAAx] le one (inverseRadius q) :=
    positive_product _ _ Common.one_le_two (Common.one_le_succ _)
  have fit : Γ ⊢[PRAAx] le (inverseRadius q) R :=
    le_trans (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right (inverseRadius q) Common.one_le_two))
      (le_trans (le_add_left (two*inverseRadius q) _) hR)
  have slope := PrimeWindowNearOneDerivativeBound.scheduled_derivative q o J k z hq ho hk0
    (distance_radius_mono_den hRad fit near)
  exact log_table_error _ _ K _ z (two*N) _ (scheduled_table_length q o J k)
    (PrimeRemainderChartCenter.scheduled_degree_positive q J k)
    (positive_product _ _ Common.one_le_two hN1)
    (scheduled_lower M A e o J k N R z hM h4 he ho level hN hk hk0 hz hR near)
    (scheduled_defect M A e o J k N R z hM h4 he ho level hN hk hk0 hz hR near) slope

/-! ## The principal source -/

/-- The model of `-G'/G` for the pole-corrected principal source, expanded about the pole. -/
def principalTable (M J k K : PTm n) : PTm n :=
  logTable (source M J k) (horizon M J k) K
    (reciprocal (evaluate (source M J k) (centeredVertex J one zero one zero)))

theorem principal_table_length (M J k K : PTm n) :
    Γ ⊢[PRAAx] length (principalTable M J k K) ≐ succ (pred (horizon M J k)+K*horizon M J k) :=
  log_table_length _ _ _ _

/-- **The error of the model of the principal logarithmic derivative.** For every canonical `z`
with `|z - c| ≤ 1/R`, where `R ≥ principalRadius M J`, the model is within
`derivativeCap M J·16·M/2^(K+1)` of `-G'(z)/G(z)`. -/
theorem principal_table_error (M J u R K z : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hz : Γ ⊢[PRAAx] canonical z)
    (hR : Γ ⊢[PRAAx] le (principalRadius M J) R)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one R) :
    Γ ⊢[PRAAx] distanceBounded
      (quotient
        (qnegative (GaussianRationalHornerDerivative.evaluate (source M J (reportStage M J u)) z))
        (evaluate (source M J (reportStage M J u)) z))
      (evaluate (principalTable M J (reportStage M J u) K) z)
      (PrincipalRightUniformDerivative.derivativeCap M J*(two*poleDenominator M))
      (unit (succ K)) := by
  have hB : Γ ⊢[PRAAx] le one (poleDenominator M) :=
    positive_product _ _ (Common.one_le_succ (num 7)) hM
  have hR2 : Γ ⊢[PRAAx] le two R := le_trans (le_add_left two _) hR
  have slope := PrincipalRightUniformDerivative.scheduled_derivative_bounded M J
    (reportStage M J u) z hM (inner_disk J z R hz hR2 near)
  exact log_table_error _ _ K _ z (two*poleDenominator M) _ (source_length M J _)
    (PrimeRemainderChartCenter.scheduled_degree_positive M J _)
    (positive_product _ _ Common.one_le_two hB)
    (principal_lower M J u R z hM hz hR near) (principal_defect M J u R z hM hz hR near) slope

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelQuotient

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerModelGeometric
import IPRADerivations.Analysis.RationalArithmetic.Fibers.GaussianRationalFiberRightInverse
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds

/-!
# A polynomial model of the reciprocal of a stored polynomial

For a coefficient table `V` of length `N+1`, a Gaussian rational `r₀` (in the application the
reciprocal of the value of `V` at the centre of a disk) and a cap `K`,

    defect V N r₀           is a table with value  u(z) = 1 - V(z)·r₀,
    reciprocalTable V N K r₀ is a table with value  r₀·Σ_{m ≤ K} u(z)^m,

and `V(z)·evaluate (reciprocalTable V N K r₀) z = 1 - u(z)^(K+1)` at every Gaussian rational `z`
(`reciprocal_table_identity`).

* `reciprocal_against_model`: if `v·m = 1 - e`, `|v| ≥ 1/G` and `|e| ≤ A/B`, then
  `|1/v - m| ≤ A·G/B`.
* `reciprocal_table_error`: at a point `z` with `|V(z)| ≥ 1/G` and `|1 - V(z)·r₀| ≤ 1/2`,

      |1/V(z) - evaluate (reciprocalTable V N K r₀) z| ≤ G/2^(K+1).

The statement is pointwise and has no hypothesis about a disk: the two hypotheses on the point
are a lower bound for the value (a guard) and the bound `|1 - V(z)·r₀| ≤ 1/2` for the defect. The
module does not derive the bound for the defect from a derivative cap of `V`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelReciprocal

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianCoefficientNormOrder (qsub_self)
open GaussianRationalCoefficientScaling (evaluation_linearity scaled scaled_length)
open GaussianRationalDistanceOrder (distance_symmetric reversed_difference)
open GaussianRationalFiberRightInverse (multiply_negative_right)
open GaussianRationalHorner (canonical evaluate qadd qmul qmul_canonical qzero)
open GaussianRationalLowerBounds (cancel_bounded_product lower reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded distanceBounded qnegative qnegative_canonical qsub
  qsub_canonical)
open GaussianRationalMonicReduction (singleton singleton_evaluation singleton_length)
open GaussianRationalPolynomialBuffers (added added_evaluation leftPad pad_evaluation pad_length)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_power power reciprocal)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qmul_congr qone qone_canonical
  qsub_congr)
open GaussianReciprocalHorner (qadd_commutative qadd_zero_right qmul_associative)
open PrimeWindowTowerModelGeometric (table table_identity table_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Scalars -/

/-- `1 - (1 - w) = w` for a canonical `w`. -/
theorem one_sub_one_sub (w : PTm n) (hw : Γ ⊢[PRAAx] canonical w) :
    Γ ⊢[PRAAx] qsub qone (qsub qone w) ≐ w := by
  have first : Γ ⊢[PRAAx] qsub qone (qsub qone w) ≐ qadd (qsub w qone) qone :=
    (qadd_congr (.eqRefl qone) (reversed_difference qone w)).eqTrans
      (qadd_commutative qone (qsub w qone))
  have cancel : Γ ⊢[PRAAx] qadd (qnegative qone) qone ≐ qzero :=
    (qadd_commutative (qnegative qone) qone).eqTrans (qsub_self qone)
  have second : Γ ⊢[PRAAx] qadd (qsub w qone) qone ≐ w :=
    (qadd_associative w (qnegative qone) qone).eqTrans
      ((qadd_congr (.eqRefl w) cancel).eqTrans (qadd_zero_right w hw))
  exact first.eqTrans second

/-- **The reciprocal against a model.** If `v·m = 1 - e` with `|v| ≥ 1/G` and `|e| ≤ A/B`, then
`|1/v - m| ≤ A·G/B`. -/
theorem reciprocal_against_model (v m e G A B : PTm n) (hG : Γ ⊢[PRAAx] le one G)
    (hB : Γ ⊢[PRAAx] le one B) (hv : Γ ⊢[PRAAx] lower v one G)
    (identity : Γ ⊢[PRAAx] qmul v m ≐ qsub qone e) (he : Γ ⊢[PRAAx] bounded e A B) :
    Γ ⊢[PRAAx] distanceBounded (reciprocal v) m (A*G) B := by
  have inverse : Γ ⊢[PRAAx] qmul v (reciprocal v) ≐ qone :=
    reciprocal_identity_of_lower v one G (le_refl one) hG hv
  have product : Γ ⊢[PRAAx] qmul (qsub (reciprocal v) m) v ≐ qsub qone (qsub qone e) :=
    (qmul_commutative _ v).eqTrans
      ((multiplication_difference v (reciprocal v) m).eqSymm.eqTrans (qsub_congr inverse identity))
  have near : Γ ⊢[PRAAx] distanceBounded (qsub qone e) qone A B :=
    bound_congr (qadd_sub_cancel qone (qnegative e) (qnegative_canonical e)).eqSymm (.eqRefl _)
      (.eqRefl _) (bounded_negative e A B hB he)
  have far : Γ ⊢[PRAAx] bounded (qsub qone (qsub qone e)) A B :=
    distance_symmetric _ _ _ _ hB near
  exact cancel_bounded_product (qsub (reciprocal v) m) v A B G (qsub_canonical _ _) hB hG hv
    (bound_congr product.eqSymm (.eqRefl _) (.eqRefl _) far)

/-! ## The tables -/

/-- The table of `1 - V(X)·r₀`. -/
def defect (V N r₀ : PTm n) : PTm n :=
  added (leftPad (singleton qone) N) (scaled V (qnegative r₀)) (succ N)

/-- The table of `r₀·Σ_{m ≤ K} (1 - V(X)·r₀)^m`. -/
def reciprocalTable (V N K r₀ : PTm n) : PTm n := scaled (table (defect V N r₀) N K) r₀

ipra_subst defect
ipra_subst reciprocalTable

theorem defect_length (V N r₀ : PTm n) : Γ ⊢[PRAAx] length (defect V N r₀) ≐ succ N :=
  GaussianRationalPolynomialBuffers.added_length _ _ _

theorem reciprocal_table_length (V N K r₀ : PTm n) :
    Γ ⊢[PRAAx] length (reciprocalTable V N K r₀) ≐ succ (K*N) :=
  (scaled_length _ _).eqTrans (table_length _ _ _)

/-- The value of the defect table: `1 - V(z)·r₀`. -/
theorem defect_evaluation (V N r₀ z : PTm n) (hV : Γ ⊢[PRAAx] length V ≐ succ N) :
    Γ ⊢[PRAAx] evaluate (defect V N r₀) z ≐ qsub qone (qmul (evaluate V z) r₀) := by
  have hPad : Γ ⊢[PRAAx] length (leftPad (singleton qone) N) ≐ succ N :=
    (pad_length _ _).eqTrans ((congrAdd (.eqRefl N) (singleton_length qone)).eqTrans (by ipra_ring))
  have hScaled : Γ ⊢[PRAAx] length (scaled V (qnegative r₀)) ≐ succ N :=
    (scaled_length _ _).eqTrans hV
  have constant : Γ ⊢[PRAAx] evaluate (leftPad (singleton qone) N) z ≐ qone :=
    (pad_evaluation _ _ _).eqTrans
      ((singleton_evaluation _ _).eqTrans
        (GaussianTranslatedNonconstant.recode_eq _ qone_canonical))
  have linear : Γ ⊢[PRAAx]
      evaluate (scaled V (qnegative r₀)) z ≐ qnegative (qmul (evaluate V z) r₀) :=
    (evaluation_linearity V (qnegative r₀) z).eqTrans
      ((qmul_commutative (qnegative r₀) (evaluate V z)).eqTrans
        (multiply_negative_right (evaluate V z) r₀))
  exact (added_evaluation _ _ _ z hPad hScaled).eqTrans (qadd_congr constant linear)

/-- **The identity of the reciprocal table.**
`V(z)·evaluate (reciprocalTable V N K r₀) z = 1 - (1 - V(z)·r₀)^(K+1)`. -/
theorem reciprocal_table_identity (V N K r₀ z : PTm n) (hV : Γ ⊢[PRAAx] length V ≐ succ N) :
    Γ ⊢[PRAAx] qmul (evaluate V z) (evaluate (reciprocalTable V N K r₀) z) ≐
      qsub qone (power (qsub qone (qmul (evaluate V z) r₀)) (succ K)) := by
  have value := defect_evaluation V N r₀ z hV
  have geometric := table_identity (Γ := Γ) (defect V N r₀) N K z (defect_length V N r₀)
  have back : Γ ⊢[PRAAx]
      qmul (evaluate V z) r₀ ≐ qsub qone (evaluate (defect V N r₀) z) :=
    ((qsub_congr (.eqRefl qone) value).eqTrans
      (one_sub_one_sub _ (qmul_canonical _ _))).eqSymm
  have left : Γ ⊢[PRAAx]
      qmul (evaluate V z) (evaluate (reciprocalTable V N K r₀) z) ≐
        qmul (qsub qone (evaluate (defect V N r₀) z))
          (evaluate (table (defect V N r₀) N K) z) :=
    (qmul_congr (.eqRefl _) (evaluation_linearity _ r₀ z)).eqTrans
      ((qmul_associative (evaluate V z) r₀ _).eqSymm.eqTrans (qmul_congr back (.eqRefl _)))
  exact left.eqTrans
    (geometric.eqTrans
      (qsub_congr (.eqRefl qone) (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl _) value)))

/-- **The error of the reciprocal table.** At a point `z` with `|V(z)| ≥ 1/G` and
`|1 - V(z)·r₀| ≤ 1/2`, the value of the reciprocal table is within `G/2^(K+1)` of `1/V(z)`. -/
theorem reciprocal_table_error (V N K r₀ z G : PTm n) (hV : Γ ⊢[PRAAx] length V ≐ succ N)
    (hG : Γ ⊢[PRAAx] le one G) (guard : Γ ⊢[PRAAx] lower (evaluate V z) one G)
    (small : Γ ⊢[PRAAx] bounded (qsub qone (qmul (evaluate V z) r₀)) one two) :
    Γ ⊢[PRAAx] distanceBounded (reciprocal (evaluate V z))
      (evaluate (reciprocalTable V N K r₀) z) G (unit (succ K)) := by
  have tail : Γ ⊢[PRAAx]
      bounded (power (qsub qone (qmul (evaluate V z) r₀)) (succ K)) one (unit (succ K)) :=
    bound_congr (.eqRefl _) (pw_base_one (succ K)) (.eqRefl _)
      (bounded_power _ one two (succ K) Common.one_le_two small)
  exact bound_congr (.eqRefl _) (one_mul G) (.eqRefl _)
    (reciprocal_against_model _ _ _ G one (unit (succ K)) hG
      (GaussianCoefficientNameBounds.unit_positive _) guard
      (reciprocal_table_identity V N K r₀ z hV) tail)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelReciprocal

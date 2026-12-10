import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ReferenceModelAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourWindowWeighted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerHeadTable
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The weight `φ·s·(s − 1)` and the regular part of the weighted model as coefficient tables

The contour test samples its rows at the nodes `z = centered J x S j U`, in the coordinate of the
chart: `centered J x S j U = (x − S·anchor J)/S + i·(j − U)/S`, so `z = s − anchor J` for the point
`s` of the plane. The chart is described here by one Gaussian rational `r0`, the chart coordinate
of the point `s = 0` (for the chart of `centered`, `r0 = −anchor J`):

* `chartPoint r0 z = z − r0`: the point `s` of the plane with the chart coordinate `z`;
* `chartOne r0 = r0 + 1`: the chart coordinate of `s = 1`;
* `chartPole r0 rb = rb − r0`: the point `β` of the plane with the chart coordinate `rb`.

Tables (coefficient lists in the variable `z`, evaluated by `GaussianRationalHorner.evaluate`):

* `weightTable f r0`: the product table of the two linear tables `f·z − f·r0` and `z − (r0 + 1)`;
  `weight_table_length` (length `2 + 1`), `weight_table_evaluation`:

      `weightTable f r0 (z) = ReferenceModelAlgebra.weight f (z − r0) = f·s·(s − 1)`,

  `weight_table_canonical` (canonical coefficients in the format of the continuation) and
  `weight_table_cap`: `|f| ≤ A`, `|r0| ≤ B` give
  `|weightTable(w)| ≤ (A·R + A·B)·(1·R + (B + 1))` on `|w| ≤ R`.
* `polyTable K rb κ f r0`: the linear table with the slope `polySlope = f·(κ + K)` and the constant
  `polyConstant = 1 + f·(K·(rb − (r0 + (r0 + 1))) − κ·r0)`; `poly_table_length` (length `1 + 1`),
  `poly_table_evaluation`:

      `polyTable(z) = polyValue K β κ f s = 1 + f·(κ·s) + (f·K)·(s + β − 1)`,  `s = z − r0`, `β = rb − r0`,

  the polynomial of degree one of `ReferenceModelAlgebra.weighted_model_poles`;
  `poly_table_canonical` and `poly_table_cap`: `|polySlope| ≤ A`, `|polyConstant| ≤ B` give
  `|polyTable(w)| ≤ A·R + B` on `|w| ≤ R`.
* `linear_canonical`, `linear_disk_cap`: the same two facts for an arbitrary linear table
  `PrimeWindowTowerHeadTable.linearTable ν μ` (`ν·z + μ`).

Not proved here: the bounds of `f`, `r0` and of the two coefficients of `polyTable` are hypotheses
of the caps (natural-number bounds, denominator one). Nothing is proved about contour sums.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourTables

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (canonical evaluate qadd qmul qadd_canonical qmul_canonical)
open GaussianRationalMetric (bounded qsub qnegative qnegative_canonical)
open GaussianRationalReciprocal (qone bound_congr bounded_product bounded_negative qone_bounded)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalPolynomialBuffers (added_lookup added_length subst_added)
open FinitePolePilotChain (diskCap subst_diskCap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open ChartDictionaryGerms (productTable subst_productTable product_table_length
  product_table_evaluation product_table_canonical product_disk_cap canonical_of_all)
open PrimeWindowTowerHeadTable (linearTable subst_linearTable linear_length linear_evaluation)
open ContourWindowWeighted (cap_unit)
open ReferenceModelAlgebra (weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The chart -/

/-- The point `s = z − r0` of the plane with the chart coordinate `z`. -/
def chartPoint (r0 z : PTm n) : PTm n := qsub z r0

/-- The chart coordinate `r0 + 1` of the point `s = 1`. -/
def chartOne (r0 : PTm n) : PTm n := qadd r0 qone

/-- The point `β = rb − r0` of the plane with the chart coordinate `rb`. -/
def chartPole (r0 rb : PTm n) : PTm n := qsub rb r0

ipra_subst chartPoint
ipra_subst chartOne
ipra_subst chartPole

theorem qone_canonical : Γ ⊢[PRAAx] canonical (qone : PTm n) :=
  GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl _)

/-! ### Linear tables -/

/-- A linear table has canonical coefficients. -/
theorem linear_canonical (ν μ J : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (linearTable ν μ) one J := by
  refine canonical_of_all _ _ J (linear_length ν μ) ?_
  unfold GaussianRationalSyntheticDivision.canonicalCoefficients linearTable
  ipra_enter [hi] using [subst_length, subst_added]
  exact GaussianRationalHorner.canonical_congr
    (added_lookup _ _ _ (var 0) (lt_congr (.eqRefl _) (added_length _ _ _) hi)) (qadd_canonical _ _)

/-- `|ν| ≤ A` and `|μ| ≤ B` give `|ν·w + μ| ≤ A·R + B` on `|w| ≤ R`. -/
theorem linear_disk_cap (ν μ R A B : PTm n) (hνc : Γ ⊢[PRAAx] canonical ν)
    (hμc : Γ ⊢[PRAAx] canonical μ) (hν : Γ ⊢[PRAAx] bounded ν A one)
    (hμ : Γ ⊢[PRAAx] bounded μ B one) :
    Γ ⊢[PRAAx] diskCap (linearTable ν μ) R one (A*R+B) one := by
  unfold diskCap
  ipra_enter [hw] with [hνc, hμc, hν, hμ] using [subst_linearTable]
  exact bound_congr (linear_evaluation _ _ (var 0) hνc hμc).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_sum_same _ _ _ _ _ (le_refl _)
      (bound_congr (.eqRefl _) (.eqRefl _) (one_mul one)
        (bounded_product _ _ _ _ _ _ (le_refl _) (le_refl _) hν hw)) hμ)

/-- A product of two bounds with denominator one. -/
theorem bounded_product_unit (q r A C : PTm n) (hq : Γ ⊢[PRAAx] bounded q A one)
    (hr : Γ ⊢[PRAAx] bounded r C one) : Γ ⊢[PRAAx] bounded (qmul q r) (A*C) one :=
  bound_congr (.eqRefl _) (.eqRefl _) (one_mul one)
    (bounded_product q r A one C one (le_refl _) (le_refl _) hq hr)

/-! ### The weight table -/

/-- The coefficient table of `f·(z − r0)·(z − (r0 + 1))`: the weight `f·s·(s − 1)` in the chart. -/
def weightTable (f r0 : PTm n) : PTm n :=
  productTable (linearTable (qmul f qone) (qnegative (qmul f r0)))
    (linearTable qone (qnegative (chartOne r0))) one one

ipra_subst weightTable

theorem weight_table_length (f r0 : PTm n) :
    Γ ⊢[PRAAx] length (weightTable f r0) ≐ succ (one+one) :=
  product_table_length _ _ one one

private theorem weight_core (f r0 z : PTm n) :
    Γ ⊢[PRAAx] qmul (qadd (qmul (qmul f qone) z) (qnegative (qmul f r0)))
        (qadd (qmul qone z) (qnegative (qadd r0 qone))) ≐
      qmul f (qmul (qsub z r0) (qsub (qsub z r0) qone)) := by ipra_gauss_eq

/-- **The value of the weight table**: `f·s·(s − 1)` at `s = z − r0`. -/
theorem weight_table_evaluation (f r0 z : PTm n) :
    Γ ⊢[PRAAx] evaluate (weightTable f r0) z ≐ weight f (chartPoint r0 z) := by
  unfold weightTable weight chartPoint chartOne
  exact (product_table_evaluation _ _ one one z (linear_length _ _) (linear_length _ _)).eqTrans
    ((qmul_congr (linear_evaluation _ _ z (qmul_canonical _ _) (qnegative_canonical _))
      (linear_evaluation _ _ z qone_canonical (qnegative_canonical _))).eqTrans (weight_core f r0 z))

/-- The weight table has canonical coefficients. -/
theorem weight_table_canonical (f r0 J : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (weightTable f r0) (one+one) J :=
  product_table_canonical _ _ one one J

/-- **The cap of the weight table**: `|f| ≤ A` and `|r0| ≤ B` give
`|f·(w − r0)·(w − (r0 + 1))| ≤ (A·R + A·B)·(1·R + (B + 1))` on `|w| ≤ R`. -/
theorem weight_table_cap (f r0 R A B : PTm n) (hf : Γ ⊢[PRAAx] bounded f A one)
    (h0 : Γ ⊢[PRAAx] bounded r0 B one) :
    Γ ⊢[PRAAx] diskCap (weightTable f r0) R one ((A*R+A*B)*(one*R+(B+one))) one :=
  cap_unit _ _ _ _ (product_disk_cap _ _ one one R one _ _ one one (linear_length _ _)
    (linear_length _ _) (le_refl _) (le_refl _)
    (linear_disk_cap (qmul f qone) (qnegative (qmul f r0)) R A (A*B) (qmul_canonical _ _)
      (qnegative_canonical _)
      (bound_congr (.eqRefl _) (Common.mul_one_right A) (.eqRefl _)
        (bounded_product_unit f qone A one hf qone_bounded))
      (bounded_negative _ _ _ (le_refl _) (bounded_product_unit f r0 A B hf h0)))
    (linear_disk_cap qone (qnegative (chartOne r0)) R one (B+one) qone_canonical
      (qnegative_canonical _) qone_bounded
      (bounded_negative _ _ _ (le_refl _)
        (bounded_sum_same r0 qone B one one (le_refl _) h0 qone_bounded))))

/-! ### The polynomial of degree one -/

/-- `1 + f·(κ·s) + (f·K)·(s + b − 1)`: the regular part of the weighted model without the root
sums. -/
def polyValue (K b κ f s : PTm n) : PTm n :=
  qadd (qadd qone (qmul f (qmul κ s))) (qmul (qmul f K) (qsub (qadd s b) qone))

/-- The slope `f·(κ + K)` of the regular part in the chart. -/
def polySlope (K κ f : PTm n) : PTm n := qmul f (qadd κ K)

/-- The constant `1 + f·(K·(rb − (r0 + (r0 + 1))) − κ·r0)` of the regular part in the chart. -/
def polyConstant (K rb κ f r0 : PTm n) : PTm n :=
  qadd qone (qmul f (qsub (qmul K (qsub rb (qadd r0 (chartOne r0)))) (qmul κ r0)))

/-- The coefficient table of the regular part in the chart. -/
def polyTable (K rb κ f r0 : PTm n) : PTm n :=
  linearTable (polySlope K κ f) (polyConstant K rb κ f r0)

ipra_subst polyValue
ipra_subst polySlope
ipra_subst polyConstant
ipra_subst polyTable

theorem poly_table_length (K rb κ f r0 : PTm n) :
    Γ ⊢[PRAAx] length (polyTable K rb κ f r0) ≐ succ one :=
  linear_length _ _

private theorem poly_core (K rb κ f r0 z : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul (qmul f (qadd κ K)) z)
        (qadd qone (qmul f (qsub (qmul K (qsub rb (qadd r0 (qadd r0 qone)))) (qmul κ r0)))) ≐
      qadd (qadd qone (qmul f (qmul κ (qsub z r0))))
        (qmul (qmul f K) (qsub (qadd (qsub z r0) (qsub rb r0)) qone)) := by ipra_gauss_eq

/-- **The value of the polynomial table**: `1 + f·(κ·s) + (f·K)·(s + β − 1)` at `s = z − r0`,
`β = rb − r0`. -/
theorem poly_table_evaluation (K rb κ f r0 z : PTm n) :
    Γ ⊢[PRAAx] evaluate (polyTable K rb κ f r0) z ≐
      polyValue K (chartPole r0 rb) κ f (chartPoint r0 z) := by
  unfold polyTable polySlope polyConstant polyValue chartPole chartPoint chartOne
  exact (linear_evaluation _ _ z (qmul_canonical _ _) (qadd_canonical _ _)).eqTrans
    (poly_core K rb κ f r0 z)

/-- The polynomial table has canonical coefficients. -/
theorem poly_table_canonical (K rb κ f r0 J : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (polyTable K rb κ f r0) one J :=
  linear_canonical _ _ J

/-- **The cap of the polynomial table** from bounds of its two coefficients. -/
theorem poly_table_cap (K rb κ f r0 R A B : PTm n)
    (hs : Γ ⊢[PRAAx] bounded (polySlope K κ f) A one)
    (hc : Γ ⊢[PRAAx] bounded (polyConstant K rb κ f r0) B one) :
    Γ ⊢[PRAAx] diskCap (polyTable K rb κ f r0) R one (A*R+B) one :=
  linear_disk_cap _ _ R A B (qmul_canonical _ _) (qadd_canonical _ _) hs hc

#print axioms weight_table_evaluation
#print axioms weight_table_canonical
#print axioms weight_table_cap
#print axioms poly_table_evaluation
#print axioms poly_table_canonical
#print axioms poly_table_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourTables

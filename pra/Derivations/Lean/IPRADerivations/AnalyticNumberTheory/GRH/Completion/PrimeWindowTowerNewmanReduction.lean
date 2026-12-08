import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerNewmanFunction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerRefutation

/-!
# The tower statement from a bound for the function of Newman's method at the pole

`PrimeWindowTowerNewmanFunction.newmanFunction M e J k k' z` is
`x·Σ_o (-V_o'/V_o)(z) + (1 - x·G'(z)/G(z))` with `x = z - c`, where `c` is the pole.

* `newman_function_at_pole`: at `z = c` the value is `1`, for every level, chart and stage. This
  is the residue of the pole of the principal `L`-function: the term that Newman's method detects.
* `one_not_small`: `|1| ≤ 1/2` is contradictory.
* `tower_refutation_of_pole_bound`: if, from the hypotheses `towerContext T` (the guards and an
  empty window), one derives that the function of Newman's method at the pole has absolute value
  at most `1/2`, then `towerContext T` is contradictory.
* `tower_supply_of_pole_bound`: then the fixed-base tower statement `towerSupply T` is derivable.

The hypothesis `pole` is the one statement that the contour part of Newman's method has to
supply. In the method it is the conclusion of two steps that are not derived here: the bound for
`newmanFunction z - x·(class sum up to the start of the window)` times the kernel on a contour
around the pole, which uses the empty window, and the mean-value (or maximum) property that
transfers this bound from the contour to the pole. The module is conditional on `pole` and proves
nothing about either step.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerNewmanReduction

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq_one oneCode)
open GaussianCoefficientNormOrder (qsub_self)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded bounded_iff qsub)
open GaussianRationalReciprocal (bound_congr qone)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qone_canonical
  qsub_congr qzero_add)
open QuadraticRightBoxGrid (centeredVertex)
open PrimeWindowSupplyTower (towerSupply)
open PrimeWindowTowerNewmanFunction (newmanFunction)
open PrimeWindowTowerRefutation (towerContext tower_supply_of_refutation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The value at the pole.** The function of Newman's method is `1` at the pole. -/
theorem newman_function_at_pole (M e J k k' : PTm n) :
    Γ ⊢[PRAAx] newmanFunction M e J k k' (centeredVertex J one zero one zero) ≐ qone := by
  let c := centeredVertex J one zero one zero
  have hx : Γ ⊢[PRAAx] qsub c c ≐ GaussianRationalHorner.qzero := qsub_self c
  have first (y : PTm n) : Γ ⊢[PRAAx] qmul (qsub c c) y ≐ GaussianRationalHorner.qzero :=
    (qmul_congr hx (.eqRefl y)).eqTrans (qmul_zero_left y)
  exact (qadd_congr (first _)
    ((qsub_congr (.eqRefl qone) (first _)).eqTrans (qsub_zero_right qone qone_canonical))).eqTrans
    (qzero_add qone qone_canonical)

/-- `|1| ≤ 1/2` is contradictory. -/
theorem one_not_small (h : Γ ⊢[PRAAx] bounded (qone : PTm n) one two) : Γ ⊢[PRAAx] Fm.bot := by
  have cleared := (bounded_iff (Γ := Γ) qone oneCode one one two (le_refl _) Common.one_le_two
    (GaussianRationalHorner.ofGaussian_represents _ _ (le_refl _))).iffMp h
  have four : Γ ⊢[PRAAx] le (num 4) one :=
    le_congr ((congrMul (.eqRefl _) normSq_one).eqTrans (by ipra_ring)) (by ipra_ring) cleared
  exact le_lt_absurd _ four (le_of_eq_add (d := two) (by ipra_ring))

/-- **The refutation from a bound at the pole.** In the context `towerContext T` the base is
`var 1` and the level exponent is `var 3`. If that context derives `|newmanFunction| ≤ 1/2` at
the pole, for some chart `J` and stages `k`, `k'`, it is contradictory. -/
theorem tower_refutation_of_pole_bound (T : PTm 2) (J k k' : PTm 5)
    (pole : towerContext T ⊢[PRAAx] bounded
      (newmanFunction (var 1) (var 3) J k k' (centeredVertex J one zero one zero)) one two) :
    towerContext T ⊢[PRAAx] Fm.bot :=
  one_not_small (bound_congr (newman_function_at_pole (var 1) (var 3) J k k') (.eqRefl _)
    (.eqRefl _) pole)

/-- **The tower statement from a bound at the pole.** -/
theorem tower_supply_of_pole_bound (T : PTm 2) (J k k' : PTm 5)
    (pole : towerContext T ⊢[PRAAx] bounded
      (newmanFunction (var 1) (var 3) J k k' (centeredVertex J one zero one zero)) one two) :
    ([] : List (Fm PTm 4)) ⊢[PRAAx] towerSupply T :=
  tower_supply_of_refutation T (tower_refutation_of_pole_bound T J k k' pole)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerNewmanReduction

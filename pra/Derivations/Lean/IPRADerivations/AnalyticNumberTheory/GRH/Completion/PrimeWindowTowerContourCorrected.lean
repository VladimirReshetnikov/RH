import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerContourTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerKernel

/-!
# The tower statement from a bound on the unit circle for the corrected model

In Newman's method the function on the contour is not the function `F` itself but `F(z)` minus
`(z - c)` times the part of the Dirichlet series below the start of the window. For an arbitrary
coefficient table `Hd` and the pole `c = centeredVertex J one zero one zero`,

    correctedModel M e J k k' K Hd  has the value  newmanModel(z) + (z - c)·Hd(z)  at z

(`corrected_evaluation`) and the value `1` at the pole (`corrected_at_pole`). The table `Hd` is
meant to be the negative of a polynomial table of the part of the class sum below the start of
the window; this module assumes nothing about it.

`tower_supply_of_corrected_circle_bound`: with the kernel table
`PrimeWindowTowerKernel.kernelTable p l d Kq`, if the context `towerContext T` derives

    1 ≤ d,   j ≤ Kq,   (A + 2)·j!·d^j ≤ p^j,

and, for every canonical Gaussian rational `w` with `|w| = 1`,

    |(newmanModel(z) + (z - c)·Hd(z))·kernelTable(w)| ≤ A,     z = c + w/X,

then `towerSupply T` is derivable. The floor of the kernel at the centre is
`PrimeWindowTowerKernel.kernel_floor`. The module is conditional on the bound on the circle
(`circle`); it does not construct `Hd` and proves no bound on the circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerContourCorrected

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNormOrder (qsub_self)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qone_canonical)
open GaussianReciprocalHorner (qadd_zero_right)
open PrimeWindowSupplyTower (towerSupply)
open PrimeWindowTowerContourReduction (modelDegree newman_model_length)
open PrimeWindowTowerContourTable (circleBound tower_supply_of_circle_bound)
open PrimeWindowTowerKernel (kernelTable kernel_floor kernel_length)
open PrimeWindowTowerModelCombine (joined joined_evaluation joined_length shifted
  shifted_evaluation shifted_length)
open PrimeWindowTowerModelNewman (newmanModel newman_model_at_pole)
open PrimeWindowTowerRefutation (towerContext)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The model plus `(X - c)·Hd(X)`. -/
def correctedModel (M e J k k' K Hd : PTm n) : PTm n :=
  joined (newmanModel M e J k k' K) (shifted Hd (centeredVertex J one zero one zero))

/-- The degree of the corrected model. -/
def correctedDegree (M e J k k' K Hd : PTm n) : PTm n :=
  modelDegree M e J k k' K+succ (length Hd)

theorem corrected_length (M e J k k' K Hd : PTm n) :
    Γ ⊢[PRAAx] length (correctedModel M e J k k' K Hd) ≐
      succ (correctedDegree M e J k k' K Hd) :=
  (joined_length _ _).eqTrans
    ((congrAdd (newman_model_length M e J k k' K) (shifted_length Hd _)).eqTrans
      (succ_add _ _))

/-- **The value of the corrected model.** -/
theorem corrected_evaluation (M e J k k' K Hd z : PTm n) :
    Γ ⊢[PRAAx] evaluate (correctedModel M e J k k' K Hd) z ≐
      qadd (evaluate (newmanModel M e J k k' K) z)
        (qmul (qsub z (centeredVertex J one zero one zero)) (evaluate Hd z)) :=
  (joined_evaluation _ _ z).eqTrans (qadd_congr (.eqRefl _) (shifted_evaluation Hd _ z))

/-- **The value of the corrected model at the pole.** -/
theorem corrected_at_pole (M e J k k' K Hd : PTm n) :
    Γ ⊢[PRAAx] evaluate (correctedModel M e J k k' K Hd) (centeredVertex J one zero one zero) ≐
      qone :=
  (corrected_evaluation M e J k k' K Hd _).eqTrans
    ((qadd_congr (newman_model_at_pole M e J k k' K)
      ((qmul_congr (qsub_self _) (.eqRefl _)).eqTrans (qmul_zero_left _))).eqTrans
      (qadd_zero_right qone qone_canonical))

/-- **The tower statement from a bound on the unit circle for the corrected model.** In the
context `towerContext T` the base is `var 1` and the level exponent is `var 3`. -/
theorem tower_supply_of_corrected_circle_bound (T : PTm 2)
    (J k k' K X Hd p l d Kq j A : PTm 5)
    (hd : towerContext T ⊢[PRAAx] le one d)
    (hj : towerContext T ⊢[PRAAx] le j Kq)
    (large : towerContext T ⊢[PRAAx] le ((A+two)*(fact j*pw d j)) (pw p j))
    (circle : towerContext T ⊢[PRAAx]
      circleBound (correctedModel (var 1) (var 3) J k k' K Hd) J X (kernelTable p l d Kq) A) :
    ([] : List (Fm PTm 4)) ⊢[PRAAx] towerSupply T :=
  tower_supply_of_circle_bound T (correctedModel (var 1) (var 3) J k k' K Hd)
    (correctedDegree (var 1) (var 3) J k k' K Hd) J X (kernelTable p l d Kq) (Kq*two) A
    (corrected_length (var 1) (var 3) J k k' K Hd) (kernel_length p l d Kq)
    (corrected_at_pole (var 1) (var 3) J k k' K Hd) (kernel_floor p l d Kq j A hd hj large)
    circle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerContourCorrected

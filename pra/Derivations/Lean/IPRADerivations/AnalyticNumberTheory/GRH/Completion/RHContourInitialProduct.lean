import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourBarrierRebase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinGrid
import IPRADerivations.Analysis.Exponential.PositiveAxis.GaussianPositiveExponentialMajorant

/-! The signed initial disk uses a perturbation with either sign of
the real part. Bound the finite exponential on its full disk before
changing the observation clock of the positive kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialProduct

open_ipra
open LeanProofs.IPRA.Analysis
open ClosedFormsPowerNames (RepF mellin_barrier_product representative_regular)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerIntegrandName (coefficient powerF powerData)
open GaussianEulerPowerIncrement (point)
open GaussianExponentialReference (recode_fixed unit_monotone)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameArithmetic (multiply_at multiplyModulus)
open GaussianNameEquivalence (cross_diagonal_at point_at)
open GaussianPositiveExponentialMajorant (disk_bound)
open GaussianRationalDistanceOrder (distance_congr distance_two_errors distance_radius_mono_den)
open GaussianRationalHorner (qadd qmul qmul_canonical canonical)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen)
open PrimeRemainderPositiveLaplaceExponentialRepresentative (sample)
open RHContourBarrierRebase (barrier_bound)
open RHContourMellinFactor (exponent_read)
open RHContourMellinGrid (log_bound point_distance ready)
open RHContourMellinWindow (logNode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (M L : PTm n) := pw (num 3) (M*L)*two+num 22

ipra_subst cost

theorem product (g : Grid) (N i x d M L m p t c J W z B : PTm n)
    (grid : Γ ⊢[PRAAx] ready g N x d M L m) (hi : Γ ⊢[PRAAx] lt i N)
    (hp : Γ ⊢[PRAAx] le m p) (ht : Γ ⊢[PRAAx] le m t)
    (hc : Γ ⊢[PRAAx] bounded c M one) (can : Γ ⊢[PRAAx] canonical c)
    (hw : Γ ⊢[PRAAx] le one W)
    (arg : Γ ⊢[PRAAx] coefficient z B ≐ qadd c (qnegative (radiusPoint J W))) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (sample p (nodeNum g i x) (nodeDen g x) J W)
        (scalarSum (qmul c (logNode g i x)) d))
      (point t z B (nodeNum g i x) (nodeDen g x)) (cost M L) (unit m) := by
  let a := nodeNum g i x
  let b := nodeDen g x
  let Z := rawGaussian c
  let D := rawDen c
  let u := powerData (shifted Z D) D a b
  let y := PrimeRemainderPositiveLaplaceExponentialRepresentative.data a b J W
  let r := GaussianFastValueCut.exponent (multiplyModulus powerF RepF u y) t
  have hb : Γ ⊢[PRAAx] le one b := unit_positive _
  have ha : Γ ⊢[PRAAx] le b a := le_add_right _ _
  have hs : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b := .andI (le_trans hb ha) hb
  have hr : Γ ⊢[PRAAx] le m r := le_trans ht (le_add_right _ _)
  have hu := unit_positive (Γ := Γ) m
  have e := exponent_read c can
  have node : Γ ⊢[PRAAx] le a (pw two L*b) :=
    le_trans (add_le_add_left _ (add_le_add_left _ (le_of_lt hi))) grid.andE₁
  have hlog := log_bound g i x L node
  have wide := disk_bound (Γ := Γ) (qmul c (logNode g i x)) (M*L) d (by ipra_bound_arith)
  have near := distance_two_errors _ _ _ _ _ (unit_positive p) (unit_positive r) hu
    (unit_monotone hp) (unit_monotone hr) (point_at RepF y p r (representative_regular a b J W hs))
  have first := distance_congr (qmul_commutative _ _) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hu wide near)
  have actual := point_distance g N i x d M L m (shifted Z D) D r c grid hi (raw_den_positive _) hr hc e
  have second := distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hu (barrier_bound r a b J W hb ha hw) actual)
  have link := cross_diagonal_at t (mellin_barrier_product Z D z B a b J W hs hw
    (arg.eqTrans (qadd_congr e.eqSymm (.eqRefl _))))
  have read := (multiply_at (Γ := Γ) powerF RepF u y t).eqTrans (recode_fixed _ (qmul_canonical _ _))
  have last := distance_radius_mono_den hu (unit_monotone ht)
    (distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) link)
  unfold cost
  ipra_metric_chain [first,second,last]

#print axioms product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialProduct

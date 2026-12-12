import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierIntegralCoordinate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticGaussBasis
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScale

/-! At the original phase clocks the scaled Fourier observation
approximates the exact integral matrix coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierIntegralObservation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_den)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product_one qone qone_bounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumFourierIntegralCoordinate (clearedCoordinate cleared_original)
open TerminalVacuumFourierShiftMatrix (table table_shape)
open TerminalVacuumFourierShiftRows (sourceData torsionDenominator)
open TerminalVacuumFourierTorsionCoordinate (integralBasis)
open TerminalVacuumQuadraticCoordinate (sample cap sampled_at_unit)
open TerminalVacuumQuadraticGaussBasis (gauss_bound radius)
open TwistThetaOrdinaryGaussRows (gaussSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def basisRadius (d : PTm n) := one+radius d

def boundNumerator (d M P x : PTm n) :=
  torsionDenominator M P*(phi P*cap (table false P x) (table true P x) P (basisRadius d))

def clock (d M P x s : PTm n) := s+binaryLength (boundNumerator d M P x)

theorem basis_bound (d p : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] bounded (integralBasis d p) (basisRadius d) one := by
  have twoPos : Γ ⊢[PRAAx] le one two := le_succ_self one
  have half : Γ ⊢[PRAAx] bounded (radiusPoint one two) one one :=
    bounded_radius_mono_den (le_refl one) twoPos (radius_bounded one two twoPos)
  have add := bounded_sum_same qone (gaussSum d p) one (radius d) one (le_refl one) qone_bounded
    (gauss_bound d p hd)
  exact bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) (bounded_product_one half add)

/-- The unchanged finite Fourier sample, multiplied by M·P³,
approximates the two integral traces in the actual quadratic embedding. -/
theorem observed (d p b M X G Z j k a t : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hM : Γ ⊢[PRAAx] le one M)
    (hk : Γ ⊢[PRAAx] le k (succ b)) (cop : Γ ⊢[PRAAx] gcd (succ b) a ≐ one) :
    let P := succ b
    let x := sourceData M P X G Z j
    let w := integralBasis d p
    let F := table false P x
    let H := table true P x
    let D := torsionDenominator M P
    Γ ⊢[PRAAx] distanceBounded (qmul (naturalPoint D) (sample F H P k w a t))
      (clearedCoordinate P k w x) (boundNumerator d M P x) (P*unit t) := by
  intro P x w F H D
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ b
  have err := sampled_at_unit b F H k w (basisRadius d) a t
    (table_shape false P x) (table_shape true P x) hk cop (basis_bound d p hd)
  have hden := Common.one_le_mul P (unit t) hP (unit_positive t)
  have scaled := distance_mul_left_one hden (natural_point_bound D) err
  exact distance_congr (.eqRefl _) (cleared_original d p b M X G Z j k hM hk) (.eqRefl _) (.eqRefl _) scaled

/-- One computed phase clock pays the entire normalization cost
at the originally requested dyadic accuracy. -/
theorem observed_paid (d p b M X G Z j k a s : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hM : Γ ⊢[PRAAx] le one M)
    (hk : Γ ⊢[PRAAx] le k (succ b)) (cop : Γ ⊢[PRAAx] gcd (succ b) a ≐ one) :
    let P := succ b
    let x := sourceData M P X G Z j
    let w := integralBasis d p
    let F := table false P x
    let H := table true P x
    let D := torsionDenominator M P
    Γ ⊢[PRAAx] distanceBounded (qmul (naturalPoint D) (sample F H P k w a (clock d M P x s)))
      (clearedCoordinate P k w x) one (P*unit s) := by
  intro P x w F H D
  let A := boundNumerator d M P x
  let u := binaryLength A
  let t := clock d M P x s
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ b
  have hs := Common.one_le_mul P (unit s) hP (unit_positive s)
  have ht := Common.one_le_mul P (unit t) hP (unit_positive t)
  have wide : Γ ⊢[PRAAx] A*(P*unit s) ≐ (P*unit s)*A := mul_comm _ _
  have paid := mul_le_mul_left (P*unit s) (binary_length_correct (Γ := Γ) A).andE₁
  have endEq : Γ ⊢[PRAAx] (P*unit s)*unit u ≐ one*(P*unit t) := by
    have h : Γ ⊢[PRAAx] unit s*unit u ≐ unit t := (pw_add two s u).eqSymm
    exact (mul_assoc _ _ _).eqTrans ((congrMul (.eqRefl P) h).eqTrans (one_mul _).eqSymm)
  exact distance_radius_mono _ _ _ _ _ _ ht hs (le_congr wide.eqSymm endEq paid)
    (observed d p b M X G Z j k a t hd hM hk cop)

#print axioms basis_bound
#print axioms observed
#print axioms observed_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierIntegralObservation

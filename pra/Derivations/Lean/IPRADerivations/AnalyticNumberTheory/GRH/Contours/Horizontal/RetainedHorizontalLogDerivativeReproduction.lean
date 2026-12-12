import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalLogDerivativePolynomial
import IPRADerivations.Analysis.Euler.VerticalBounds.Projections.GaussianEulerVerticalProjection

/-! Replace the finite kernel by the exact rational derivative kernel
on the same computed orbit and polynomial observations. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeReproduction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded qnormSq subst_bounded)
open GaussianRationalReciprocal (bounded_power bound_congr subst_reciprocal)
open GaussianRationalPowerAlgebra (unit_bounded)
open GaussianRationalFiniteSum (sum)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianBalancedRadiusSyntax (coefficient unit subst_unit)
open GaussianInitialCoefficientBound (coefficient_bound)
open GaussianRationalCoefficientRecursion (inversePoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianExponentialRealPart (projection)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open CountedDiskRationalOrbitRows (orbit_entry_unit)
open CountedDiskPoissonGeometricError (samples sampleCount subst_samples subst_sampleCount)
open RetainedHorizontalLogDerivativeSeries (order partialKernel paid_kernel_error)
open RetainedHorizontalLogDerivativeKernel (kernel)
open RetainedHorizontalLogDerivativePolynomial
  (data subst_data evaluate_as_sum coefficientCap subst_coefficientCap derivative paid_polynomial_mean)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def boundaryCap (C J : PTm n) : PTm n := succ J*coefficientCap C J
ipra_subst boundaryCap

private theorem projection_bound (C J ξ : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ J) (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one) :
    Γ ⊢[PRAAx] bounded (projection (evaluate C ξ)) (boundaryCap C J) one := by
  let X := GaussianRationalPowerExpansion.data C J ξ
  let B := coefficientCap C J
  have rows : Γ ⊢[PRAAx] summandsBounded termBody (succ J) X B one := by
    ipra_enter [hin] with [norm := hξ] using [Fm.subst_eq, GaussianRationalMetric.subst_qnormSq,
      GaussianEuclideanDistanceName.subst_fraction, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]
    let Δ := lt (var 0) (Syn.shift (succ J)) :: Γ.map Fm.shift
    let R := Syn.shift C
    let D := Syn.shift J
    let Z := Syn.shift ξ
    let A := coefficientCap R D
    let j : PTm (n+1) := var 0
    have coeff : Δ ⊢[PRAAx] bounded (coefficient R D j) A one :=
      GaussianMonicResidualRadius.bounded_of_l1 _ _ (coefficient_bound R (succ D) (monus D j)
        (Order.lt_succ_of_le (Common.monus_le_self D j)))
    have p := bound_congr (.eqRefl _) (pw_base_one j) (pw_base_one j)
      (bounded_power Z one one j (le_refl one) (unit_bounded Z norm))
    have term : Δ ⊢[PRAAx] bounded (inst2 termBody j (GaussianRationalPowerExpansion.data R D Z)) A one :=
      bound_congr (term_body_at R D Z j).eqSymm (Common.mul_one_right A) (one_mul one)
        (GaussianRationalReciprocal.bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one) coeff p)
    simpa only [Δ, R, D, Z, A, j, X, B, Syn.shift, GaussianRationalPowerExpansion.subst_data,
      subst_coefficientCap, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using term
  exact GaussianEulerVerticalProjection.projection_bound _ _ _ (le_refl one)
    (bound_congr (evaluate_as_sum C J ξ hC).eqSymm (.eqRefl _) (.eqRefl _)
      (uniform_sum_bound termBody _ X B one (le_refl one) rows))

private theorem subst_kernel {m : ℕ} (σ : Fin n → PTm m) (ξ z : PTm n) :
    Syn.subst σ (kernel ξ z) = kernel (Syn.subst σ ξ) (Syn.subst σ z) := by
  simp [kernel, GaussianDominantPairAlgebra.subst_radiusPoint, subst_reciprocal, two, one]

private theorem subst_partialKernel {m : ℕ} (σ : Fin n → PTm m) (ξ z d : PTm n) :
    Syn.subst σ (partialKernel ξ z d) = partialKernel (Syn.subst σ ξ) (Syn.subst σ z) (Syn.subst σ d) := by
  simp [partialKernel, RetainedHorizontalLogDerivativeSeries.argument, two, one]

def observation (ξ z C : PTm n) : PTm n := qmul (kernel ξ z) (projection (evaluate C ξ))
ipra_subst observation [subst_kernel]

def orbitBody : PTm 2 :=
  observation (entry (fstT (var 1)) (var 0)) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1)))))

theorem orbit_at (S d z C J i : PTm n) :
    Γ ⊢[PRAAx] inst2 orbitBody i (data S d z C J) ≐ observation (entry S i) z C := by
  simp only [orbitBody, data, inst2, subst_observation, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let p := snd_pair (Γ := Γ) S (pairT d (pairT z (pairT C J)))
  ipra_congr (observation (entry (var 0) (var 1)) (var 2) (var 3) : PTm 4)
    with [fst_pair _ _, .eqRefl i, p.sndE.fstE, p.sndE.sndE.fstE]

def orbitMean (a T d z C J : PTm n) : PTm n :=
  let N := sampleCount a
  qmul (inversePoint N) (sum orbitBody N (data (samples a T) d z C J))

/-- At each rational point the finite-kernel error scales by the same
rough polynomial cap. Averaging cancels the number of observations. -/
theorem exact_kernel_transfer (a T d z C J p : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ J)
    (hz : Γ ⊢[PRAAx] bounded z (num 19) (num 20))
    (hd : Γ ⊢[PRAAx] succ d ≐ order p) :
    Γ ⊢[PRAAx] distanceBounded (orbitMean a T d z C J)
      (RetainedHorizontalLogDerivativePolynomial.orbitMean a T d z C J)
      (boundaryCap C J) (unit p) := by
  let S := samples a T
  let N := sampleCount a
  let X := data S d z C J
  let A := boundaryCap C J
  let V := unit p
  let t := RetainedHorizontalLogDerivativePolynomial.orbitBody
  have hN : Γ ⊢[PRAAx] le one N := by ipra_pos
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos
  have rows : Γ ⊢[PRAAx] termsDistance orbitBody t N X X A V := by
    ipra_enter [hi] with [len := hC, z' := hz, d' := hd] using
      [N, subst_sampleCount, LeanProofs.IPRA.Foundations.SequenceComposition.subst_length,
       subst_bounded, PTm.subst_num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    let a' := Syn.shift a
    let T' := Syn.shift T
    let D := Syn.shift d
    let Z := Syn.shift z
    let R := Syn.shift C
    let J' := Syn.shift J
    let P := Syn.shift p
    let i : PTm (n+1) := var 0
    let Q := samples a' T'
    let ξ := entry Q i
    let w := projection (evaluate R ξ)
    let F := kernel ξ Z
    let K := partialKernel ξ Z (succ D)
    let Δ := lt i (sampleCount a') :: Γ.map Fm.shift
    have circle := (orbit_entry_unit (rotation a' T') (sampleCount a') i hi (rotation_unit a' T')).andE₂
    have d'' : Δ ⊢[PRAAx] succ D ≐ order P := by
      simpa only [Δ, i, a', D, P, order, Syn.shift, PTm.subst_mul, PTm.subst_add, PTm.subst_num] using d'
    have read : Δ ⊢[PRAAx] K ≐ partialKernel ξ Z (order P) := by
      ipra_congr (partialKernel (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl ξ, .eqRefl Z, d''] using [subst_partialKernel]
    have hP : Δ ⊢[PRAAx] le one (unit P) := by ipra_pos
    have hp := paid_kernel_error ξ Z P circle z'
    have dist := GaussianRationalDistanceOrder.distance_symmetric _ _ _ (unit P) hP
      (distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) hp)
    have error := distance_mul_left_one hP (projection_bound R J' ξ len circle) dist
    have lhs := (orbit_at (Γ := Δ) Q D Z R J' i).eqTrans (GaussianRationalPowerAlgebra.qmul_commutative F w)
    have rhs := (RetainedHorizontalLogDerivativePolynomial.orbit_at (Γ := Δ) Q D Z R J' i).eqTrans
      (GaussianRationalPowerAlgebra.qmul_commutative K w)
    simpa only [Δ, a', T', D, Z, R, J', P, i, Q, S, X, A, V, Syn.shift, subst_data,
      subst_samples, subst_boundaryCap, subst_unit] using
      distance_congr lhs.eqSymm rhs.eqSymm (Common.mul_one_right _) (.eqRefl _) error
  have total := sum_distance orbitBody t N X X A V hV rows
  have mean := distance_mul_left hN hV (GaussianRationalDivisionByNatural.inverse_bound N hN) total
  exact distance_radius_mono _ _ _ _ _ _ (GaussianRationalHorner.positive_product _ _ hN hV) hV (by ipra_le!) mean

def kernelPrecision (C J k : PTm n) : PTm n := (succ k+binaryLength (boundaryCap C J))+J
def kernelDegree (C J k : PTm n) : PTm n := pred (order (kernelPrecision C J k))

def paidMeanExact (C J z k : PTm n) : PTm n :=
  let D := kernelDegree C J k
  let a := RetainedHorizontalLogDerivativeMonomial.level D J
  let T := RetainedHorizontalLogDerivativeMonomial.precision D J (coefficientCap C J)
    (RetainedHorizontalLogDerivativePolynomial.reserve J (succ k))
  orbitMean a T D z C J

/-- A computed exact-kernel fold reproduces the finite derivative
to any requested dyadic accuracy on the selected disk. -/
theorem paid_exact_mean (C J z k : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ J) (hz : Γ ⊢[PRAAx] bounded z (num 19) (num 20)) :
    Γ ⊢[PRAAx] distanceBounded (paidMeanExact C J z k) (derivative C J z) one (unit k) := by
  let p := kernelPrecision C J k
  let D := kernelDegree C J k
  let v := succ k
  let a := RetainedHorizontalLogDerivativeMonomial.level D J
  let T := RetainedHorizontalLogDerivativeMonomial.precision D J (coefficientCap C J)
    (RetainedHorizontalLogDerivativePolynomial.reserve J v)
  let B := boundaryCap C J
  have hP : Γ ⊢[PRAAx] le one (order p) := by ipra_pos using [order]
  have hd : Γ ⊢[PRAAx] succ D ≐ order p := (Common.pos_of_one_le hP).eqSymm
  have hD : Γ ⊢[PRAAx] le J (succ D) := by ipra_le! with [hd] using [order, p, kernelPrecision, v]
  have zOne : Γ ⊢[PRAAx] bounded z one one :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (by ipra_pos) (le_refl one) (by ipra_le!) hz
  have pay : Γ ⊢[PRAAx] le (B*unit v) (unit p) :=
    le_trans (le_congr (mul_comm (unit v) B) (pw_add two v (binaryLength B)).eqSymm
      (mul_le_mul_left (unit v) (binary_length_correct (Γ := Γ) B).andE₁))
      (pw_le_pw_exp (by ipra_pos) (le_add_right _ J))
  have first := distance_radius_mono _ _ B (unit p) one (unit v) (by ipra_pos) (by ipra_pos)
    (by ipra_le! with [pay]) (exact_kernel_transfer a T D z C J p hC hz hd)
  have second := paid_polynomial_mean D z C J v hC zOne hD
  have both := distance_triangle_same _ _ _ one one (unit v) (by ipra_pos) first second
  exact distance_radius_mono _ _ (one+one) (unit v) one (unit k) (by ipra_pos) (by ipra_pos)
    (by ipra_le! with [pw_succ (Γ := Γ) two k] using [v, unit]) both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeReproduction

import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalLogDerivativeMonomial

/-! Sum the monomial derivative approximation at one common orbit for
the real part of an actual boundary polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativePolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate hornerF qmul)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini
  (row rowBody row_entry rowFirst rowSumBody row_sum_at column columnBody column_entry columnFirst columnSumBody column_sum_at)
open GaussianRationalRiemannRefinement (sum_distance termsDistance)
open GaussianRationalPowerExpansion (termBody term_body_at terms_length power_expansion)
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient unit unit_positive subst_unit)
open GaussianInitialCoefficientBound (initialBound coefficient_bound)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalCoefficientRecursion (inversePoint subst_inversePoint)
open GaussianExponentialRealPart (projection)
open RationalGaussianRealPart (realBody embedBody real_sum embed_sum embed_congr)
open CountedDiskPoissonGeometricError (samples sampleCount subst_samples subst_sampleCount)
open RetainedHorizontalLogDerivativeSeries (partialKernel)
open RetainedHorizontalLogDerivativeMonomial (orbitMean derivativeMonomial level precision paid_orbit_mean)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (S d z C J : PTm n) : PTm n := pairT S (pairT d (pairT z (pairT C J)))
ipra_subst data

def observation (ξ d z C : PTm n) : PTm n :=
  qmul (partialKernel ξ z (succ d)) (projection (evaluate C ξ))

private theorem subst_partialKernel {m : ℕ} (σ : Fin n → PTm m) (ξ z d : PTm n) :
    Syn.subst σ (partialKernel ξ z d) = partialKernel (Syn.subst σ ξ) (Syn.subst σ z) (Syn.subst σ d) := by
  simp [partialKernel,RetainedHorizontalLogDerivativeSeries.argument,two,one]

ipra_subst observation [subst_partialKernel]

def orbitBody : PTm 2 :=
  observation (entry (fstT (var 1)) (var 0)) (fstT (sndT (var 1)))
    (fstT (sndT (sndT (var 1)))) (fstT (sndT (sndT (sndT (var 1)))))

theorem orbit_at (S d z C J i : PTm n) :
    Γ ⊢[PRAAx] inst2 orbitBody i (data S d z C J) ≐ observation (entry S i) d z C := by
  simp only [orbitBody, data, inst2, subst_observation, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let p := snd_pair (Γ := Γ) S (pairT d (pairT z (pairT C J)))
  ipra_congr (observation (entry (var 0) (var 1)) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair _ _, .eqRefl i, p.fstE, p.sndE.fstE, p.sndE.sndE.fstE]

def gridTerm (ξ d z C J j : PTm n) : PTm n :=
  RetainedHorizontalLogDerivativeGrid.observation ξ d z (coefficient C J j) j
ipra_subst gridTerm

def gridBody : PTm 3 :=
  gridTerm (entry (fstT (var 2)) (var 0)) (fstT (sndT (var 2))) (fstT (sndT (sndT (var 2))))
    (fstT (sndT (sndT (sndT (var 2))))) (sndT (sndT (sndT (sndT (var 2))))) (var 1)

private theorem grid_at (S d z C J i j : PTm n) :
    Γ ⊢[PRAAx] inst3 gridBody i j (data S d z C J) ≐ gridTerm (entry S i) d z C J j := by
  simp only [gridBody, data, inst3, subst_gridTerm, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let p := snd_pair (Γ := Γ) S (pairT d (pairT z (pairT C J)))
  ipra_congr (gridTerm (entry (var 0) (var 1)) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [fst_pair _ _, .eqRefl i, p.fstE, p.sndE.fstE, p.sndE.sndE.fstE, p.sndE.sndE.sndE, .eqRefl j]

theorem evaluate_as_sum (C J ξ : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ J) :
    Γ ⊢[PRAAx] evaluate C ξ ≐ sum termBody (succ J) (GaussianRationalPowerExpansion.data C J ξ) :=
  (power_expansion C J ξ hC).eqTrans (congrAp3 hornerF (terms_length C J ξ) (.eqRefl _) (.eqRefl qone))

private theorem row_sum (S d z C J i : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ J) :
    Γ ⊢[PRAAx] row gridBody i (succ J) (data S d z C J) ≐ observation (entry S i) d z C := by
  let ξ := entry S i
  let K := partialKernel ξ z (succ d)
  let V := GaussianRationalPowerExpansion.data C J ξ
  let r := embedBody (realBody termBody)
  have real : Γ ⊢[PRAAx] projection (evaluate C ξ) ≐ sum r (succ J) V :=
    (embed_congr ((congrFst (evaluate_as_sum C J ξ hC)).eqTrans (real_sum termBody (succ J) V))).eqTrans
      (embed_sum (realBody termBody) (succ J) V)
  have read : Γ ⊢[PRAAx] row gridBody i (succ J) (data S d z C J) ≐
      sum (multiplyBody r) (succ J) (pairT K V) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (rowBody gridBody) (multiplyBody r) _ _ _ ?_
    ipra_enter [_hj] using [ξ, K, V, subst_partialKernel]
    rw [← GaussianRationalFubini.row_body_at]
    have rt (u : PTm (n+1)) : inst2 r (var 0) u = projection (inst2 termBody (var 0) u) := by
      simp [r, embedBody, realBody, projection, inst2]
    refine ((row_entry gridBody _ (var 0) _).eqTrans (grid_at _ _ _ _ _ _ (var 0))).eqTrans ?_
    refine ((multiply_body_at r _ (var 0) _).eqTrans ?_).eqSymm
    rw [rt]
    refine qmul_congr (.eqRefl _) ?_
    change _ ⊢[PRAAx] projection _ ≐ projection (GaussianOffDominantTerms.term _ _ _ _)
    ipra_congr (projection (var 0) : PTm 1) with [term_body_at _ _ _ (var 0)]
  exact read.eqTrans ((sum_multiply r K (succ J) V).eqTrans (qmul_congr (.eqRefl _) real.eqSymm))

private theorem column_sum (S d z C J N j : PTm n) :
    Γ ⊢[PRAAx] column gridBody j N (data S d z C J) ≐
      sum RetainedHorizontalLogDerivativeGrid.orbitBody N
        (RetainedHorizontalLogDerivativeGrid.data S d z (coefficient C J j) j) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded (columnBody gridBody) _ N _ _ ?_
  ipra_enter [_hi]
  rw [← GaussianRationalFubini.column_body_at]
  exact ((column_entry gridBody (var 0) _ _).eqTrans (grid_at _ _ _ _ _ (var 0) _)).eqTrans
    (RetainedHorizontalLogDerivativeGrid.orbit_at _ _ _ _ _ (var 0)).eqSymm

def orbitMean (a T d z C J : PTm n) : PTm n :=
  let N := sampleCount a
  qmul (inversePoint N) (sum orbitBody N (data (samples a T) d z C J))

def degreeTerm (a T d z C J j : PTm n) : PTm n :=
  RetainedHorizontalLogDerivativeMonomial.orbitMean a T d z (coefficient C J j) j
ipra_subst degreeTerm [RetainedHorizontalLogDerivativeMonomial.orbitMean, RetainedHorizontalLogDerivativeGrid.subst_data]

def degreeData (a T d z C J : PTm n) : PTm n := pairT a (pairT T (pairT d (pairT z (pairT C J))))
ipra_subst degreeData

def degreeBody : PTm 2 :=
  degreeTerm (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (fstT (sndT (sndT (sndT (sndT (var 1))))))
    (sndT (sndT (sndT (sndT (sndT (var 1)))))) (var 0)

theorem degree_at (a T d z C J j : PTm n) :
    Γ ⊢[PRAAx] inst2 degreeBody j (degreeData a T d z C J) ≐ degreeTerm a T d z C J j := by
  simp only [degreeBody, degreeData, inst2, subst_degreeTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let p := snd_pair (Γ := Γ) a (pairT T (pairT d (pairT z (pairT C J))))
  ipra_congr (degreeTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [fst_pair _ _, p.fstE, p.sndE.fstE, p.sndE.sndE.fstE, p.sndE.sndE.sndE.fstE, p.sndE.sndE.sndE.sndE, .eqRefl j]

/-- All monomials use the same exact orbit and the same kernel. -/
theorem polynomial_orbit_by_degree (a T d z C J : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ J) :
    Γ ⊢[PRAAx] orbitMean a T d z C J ≐ sum degreeBody (succ J) (degreeData a T d z C J) := by
  let S := samples a T
  let N := sampleCount a
  let X := data S d z C J
  let M := succ J
  let F := inversePoint N
  let t := columnSumBody gridBody
  have orbit : Γ ⊢[PRAAx] sum orbitBody N X ≐ rowFirst gridBody N M X := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [_hin] with [len := hC] using [M, X,
      LeanProofs.IPRA.Foundations.SequenceComposition.subst_length]
    rw [← GaussianRationalFubini.row_sum_body_at]
    exact (orbit_at _ _ _ _ _ (var 0)).eqTrans
      ((row_sum_at gridBody (var 0) _ _).eqTrans (row_sum _ _ _ _ _ (var 0) len)).eqSymm
  have degree : Γ ⊢[PRAAx] sum (multiplyBody t) M (pairT F (pairT N X)) ≐
      sum degreeBody M (degreeData a T d z C J) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [_hj] using [X, F, S, N]
    exact ((multiply_body_at t _ (var 0) _).eqTrans
      (qmul_congr (.eqRefl _) ((column_sum_at gridBody (var 0) _ _).eqTrans
        (column_sum _ _ _ _ _ _ (var 0))))).eqTrans
      (degree_at _ _ _ _ _ _ (var 0)).eqSymm
  exact (qmul_congr (.eqRefl F) (orbit.eqTrans (GaussianRationalFubini.fubini gridBody N M X))).eqTrans
    ((sum_multiply t F M (pairT N X)).eqSymm.eqTrans degree)

def derivativeTerm (C J z j : PTm n) : PTm n := derivativeMonomial z (coefficient C J j) j
ipra_subst derivativeTerm [RetainedHorizontalLogDerivativeMonomial.derivativeMonomial]

def derivativeData (C J z : PTm n) : PTm n := pairT C (pairT J z)
ipra_subst derivativeData

def derivativeBody : PTm 2 :=
  derivativeTerm (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def derivative (C J z : PTm n) : PTm n := sum derivativeBody (succ J) (derivativeData C J z)

theorem derivative_at (C J z j : PTm n) :
    Γ ⊢[PRAAx] inst2 derivativeBody j (derivativeData C J z) ≐ derivativeTerm C J z j := by
  simp only [derivativeBody, derivativeData, inst2, subst_derivativeTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let p := snd_pair (Γ := Γ) C (pairT J z)
  ipra_congr (derivativeTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair _ _, p.fstE, p.sndE, .eqRefl j]

def coefficientCap (C J : PTm n) : PTm n := initialBound C (succ J)
ipra_subst coefficientCap

def reserve (J k : PTm n) : PTm n := k+binaryLength (succ J)
ipra_subst reserve

def paidMean (d z C J k : PTm n) : PTm n :=
  orbitMean (level d J) (precision d J (coefficientCap C J) (reserve J k)) d z C J

private theorem subst_level {m : ℕ} (σ : Fin n → PTm m) (d J : PTm n) :
    Syn.subst σ (level d J) = level (Syn.subst σ d) (Syn.subst σ J) := by
  simp [level]

private theorem subst_precision {m : ℕ} (σ : Fin n → PTm m) (d J A k : PTm n) :
    Syn.subst σ (precision d J A k) = precision (Syn.subst σ d) (Syn.subst σ J) (Syn.subst σ A) (Syn.subst σ k) := by
  simp [precision, RetainedHorizontalLogDerivativeMonomial.sumBudget, subst_level]

/-- The actual common-orbit partial kernel reproduces the coefficient
derivative of the polynomial to the requested dyadic precision. -/
theorem paid_polynomial_mean (d z C J k : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ J) (hz : Γ ⊢[PRAAx] bounded z one one)
    (hd : Γ ⊢[PRAAx] le J (succ d)) :
    Γ ⊢[PRAAx] distanceBounded (paidMean d z C J k) (derivative C J z) one (unit k) := by
  let M := succ J
  let a := level d J
  let p := reserve J k
  let A := coefficientCap C J
  let T := precision d J A p
  let X := degreeData a T d z C J
  let Y := derivativeData C J z
  have rows : Γ ⊢[PRAAx] termsDistance degreeBody derivativeBody M X Y one (unit p) := by
    ipra_enter [hj] with [depth := hd, smallZ := hz] using
      [M, X, Y, a, T, A, subst_level, subst_precision, subst_bounded, subst_le]
    have bin := Order.le_of_lt_succ hj
    exact GaussianRationalDistanceOrder.distance_congr (degree_at _ _ _ _ _ _ (var 0)).eqSymm
      (derivative_at _ _ _ (var 0)).eqSymm (.eqRefl _) (.eqRefl _)
      (paid_orbit_mean _ _ _ _ (var 0) _ _ smallZ
        (GaussianMonicResidualRadius.bounded_of_l1 _ _ (coefficient_bound _ _ _
          (Order.lt_succ_of_le (Common.monus_le_self _ _))))
        bin (le_trans bin depth))
  have bound := sum_distance degreeBody derivativeBody M X Y one (unit p) (unit_positive p) rows
  have budget : Γ ⊢[PRAAx] le (M*unit k) (unit p) :=
    le_congr (mul_comm (unit k) M) (pw_add two k (binaryLength M)).eqSymm
      (mul_le_mul_left (unit k) (binary_length_correct (Γ := Γ) M).andE₁)
  exact GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _ (unit_positive p) (unit_positive k)
    (le_congr (congrMul (Common.mul_one_right M) (.eqRefl _)).eqSymm (one_mul _).eqSymm budget)
    (GaussianRationalDistanceOrder.distance_congr (polynomial_orbit_by_degree a T d z C J hC).eqSymm
      (.eqRefl _) (.eqRefl _) (.eqRefl _) bound)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativePolynomial

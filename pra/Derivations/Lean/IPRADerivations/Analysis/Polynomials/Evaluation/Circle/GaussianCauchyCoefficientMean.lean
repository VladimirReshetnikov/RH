import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianGeometricOrbitError
import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianCauchyCoefficientPrecision
import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianWeightedKernel
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.LogicTactics

/-! Extract an arbitrary original polynomial coefficient by averaging
the literal rational unit orbit against its conjugated frequency. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCauchyCoefficientMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskCauchyPolynomialError (depth subst_depth)
open CountedDiskMixedOrbitMoments (mixedBody mixedSum mixed_at)
open CountedDiskPoissonGeometricError
  (samples sampleCount momentError target subst_samples subst_sampleCount column_error)
open CountedDiskPoissonGeometricMean (gridBody gridData grid_column subst_gridData)
open CountedDiskPoissonPolynomialError (precision coefficientBudget)
open CountedDiskPoissonPolynomialMean (WeightedKernel degreeData subst_degreeData)
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient)
open GaussianCoefficientNameBounds (unit)
open GaussianCauchyCoefficientPrecision (coefficient_norm)
open GaussianInitialCoefficientBound (initialBound subst_initialBound)
open GaussianRationalCoefficientRecursion (inversePoint)
open GaussianRationalConjugation (point)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum_canonical sum_congr_bounded)
open GaussianRationalHorner (qmul canonical ofGaussian_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power qone)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSingleSlotSum (slot slotBody slot_at slot_hit slot_miss sum_slot)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRootSchedule (binary_length_correct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficientWeight (z e : PTm n) : PTm n := point (power z e)
ipra_subst coefficientWeight

def kernel : WeightedKernel where
  weight := coefficientWeight
  subst_weight := @subst_coefficientWeight

private theorem slot_symm (i j q : PTm n) : Γ ⊢[PRAAx] slot i j q ≐ slot j i q :=
  .orE (eq_or_ne i j) ((slot_hit i j q Prf.hyp0).eqTrans (slot_hit j i q Prf.hyp0.eqSymm).eqSymm)
    ((slot_miss i j q Prf.hyp0).eqTrans (slot_miss j i q (Order.ne_symm Prf.hyp0)).eqSymm)

private theorem one_power (j : PTm n) : Γ ⊢[PRAAx] power qone j ≐ qone :=
  GaussianRationalRoundedPower.qone_power j

private theorem normalized_slot (i e N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] qmul (inversePoint N) (slot i e (naturalPoint N)) ≐ slot i e qone := by
  refine .orE (eq_or_ne i e) ?_ ?_
  · exact (qmul_congr (.eqRefl _) (slot_hit i e _ Prf.hyp0)).eqTrans
      ((GaussianRationalCoefficientRecursion.inverse_multiplier N hN.wk).eqTrans (slot_hit i e _ Prf.hyp0).eqSymm)
  · exact (qmul_congr (.eqRefl _) (slot_miss i e _ Prf.hyp0)).eqTrans
      ((qmul_zero_right _).eqTrans (slot_miss i e _ Prf.hyp0).eqSymm)

private theorem raw_moment (S e i N : PTm n) :
    Γ ⊢[PRAAx] kernel.momentMean S e N i ≐ qmul (inversePoint N) (mixedSum S N i e) := by
  apply qmul_congr (.eqRefl (inversePoint N))
  refine GaussianRationalFiniteSum.sum_congr_bounded kernel.actualBody mixedBody N
    (gridData S e i) (pairT S (pairT i e)) ?_
  ipra_enter [hj] using [subst_gridData, subst_pairT]
  exact (kernel.actual_at (Syn.shift S) (Syn.shift e) (Syn.shift i) (var 0)).eqTrans
    (mixed_at (Syn.shift S) (var 0) (Syn.shift i) (Syn.shift e)).eqSymm

private theorem orbit_moment (a T i e : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (sampleCount a)) (he : Γ ⊢[PRAAx] lt e (sampleCount a))
    (hf : Γ ⊢[PRAAx] le (num 4*unit a*unit a) (unit T)) :
    Γ ⊢[PRAAx] distanceBounded (kernel.momentMean (samples a T) e (sampleCount a) i)
      (slot i e qone) (momentError a) (sampleCount a*unit T) := by
  let S := samples a T
  let N := sampleCount a
  have hN : Γ ⊢[PRAAx] le one N := by ipra_pos
  have unitBound : Γ ⊢[PRAAx] bounded qone one one :=
    GaussianRationalReciprocal.bound_congr GaussianDominantPairAlgebra.radius_one (.eqRefl _) (.eqRefl _)
      (GaussianDominantPairAlgebra.radius_bounded one one (le_refl one))
  have col := column_error a T qone i e unitBound hi he hf
  have read : Γ ⊢[PRAAx] GaussianRationalFubini.column gridBody e N (gridData S qone i) ≐ mixedSum S N i e :=
    (grid_column S qone i e N).eqTrans ((qmul_congr (one_power e) (.eqRefl _)).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_one_right _ (sum_canonical _ _ _))))
  have slotRead : Γ ⊢[PRAAx] slot e i (target a qone i) ≐ slot i e (naturalPoint N) := by
    have h : Γ ⊢[PRAAx] target a qone i ≐ naturalPoint N :=
      (qmul_congr (one_power i) (.eqRefl _)).eqTrans
        ((qmul_commutative _ _).eqTrans (qmul_one_right _ (ofGaussian_canonical _ _ (le_refl one))))
    have readSlot : Γ ⊢[PRAAx] slot e i (target a qone i) ≐ slot e i (naturalPoint N) := by
      ipra_congr (slot (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl e,.eqRefl i,h]
    exact readSlot.eqTrans (slot_symm e i _)
  have scaled := distance_mul_left hN (by ipra_pos : Γ ⊢[PRAAx] le one (unit T))
    (GaussianRationalDivisionByNatural.inverse_bound N hN)
    (distance_congr read slotRead (.eqRefl _) (.eqRefl _) col)
  exact distance_congr (raw_moment S e i N).eqSymm (normalized_slot i e N hN) (one_mul _) (.eqRefl _) scaled

private theorem slot_coefficient (C d j e : PTm n) (hc : Γ ⊢[PRAAx] canonical (coefficient C d e)) :
    Γ ⊢[PRAAx] qmul (coefficient C d j) (slot j e qone) ≐ slot j e (coefficient C d e) := by
  ipra_rcases eq_or_ne j e as h | h with *
  · have c : (j ≐ e) :: Γ ⊢[PRAAx] coefficient C d j ≐ coefficient C d e := by
      ipra_congr (coefficient (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl C, .eqRefl d, h]
    exact (qmul_congr c (slot_hit j e _ h)).eqTrans ((qmul_one_right _ hc).eqTrans (slot_hit j e _ h).eqSymm)
  · exact (qmul_congr (.eqRefl _) (slot_miss j e _ h)).eqTrans
      ((qmul_zero_right _).eqTrans (slot_miss j e _ h).eqSymm)

def orbitPrecision (d r : PTm n) : PTm n :=
  CountedDiskPoissonGeometricError.precision (depth d) (succ d) r

ipra_subst orbitPrecision [CountedDiskPoissonGeometricError.precision,CountedDiskPoissonGeometricError.subst_momentError]

def paidMean (C d e k : PTm n) : PTm n :=
  let a := depth d
  let r := precision C d k
  kernel.polynomialMean C (samples a (orbitPrecision d r)) e (sampleCount a)

private theorem degree_moment (d r i e : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (succ d)) (he : Γ ⊢[PRAAx] lt e (succ d)) :
    let a := depth d
    let T := orbitPrecision d r
    let N := sampleCount a
    Γ ⊢[PRAAx] distanceBounded (kernel.momentMean (samples a T) e N i) (slot i e qone) one (unit r) := by
  intro a T N
  let A := num 4*unit a*unit a
  let B := (succ d*momentError a)*unit r
  have paid : Γ ⊢[PRAAx] le (A+B) (unit T) := (binary_length_correct (A+B)).andE₁
  have count : Γ ⊢[PRAAx] le (succ d) N :=
    le_trans (binary_length_correct _).andE₁ (pw_le_pw_exp (by ipra_pos) (le_succ_self a))
  have hN : Γ ⊢[PRAAx] le one N := by ipra_pos
  exact distance_radius_mono _ _ (momentError a) (N*unit T) one (unit r) (by ipra_pos [hN]) (by ipra_pos)
    (by ipra_le! with [paid, mul_le_mul_right (unit T) hN] using [A, B])
    (orbit_moment a T i e (lt_of_lt_of_le hi count) (lt_of_lt_of_le he count) (le_trans (le_add_right A B) paid))

/-- Paid finite circle averaging recovers the exact requested
canonical coefficient at the independently specified dyadic rate. -/
theorem paid_coefficient_mean (C d e k : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (he : Γ ⊢[PRAAx] lt e (succ d))
    (hc : Γ ⊢[PRAAx] canonical (coefficient C d e)) :
    Γ ⊢[PRAAx] distanceBounded (paidMean C d e k) (coefficient C d e) one (unit k) := by
  let a := depth d
  let r := precision C d k
  let S := samples a (orbitPrecision d r)
  let N := sampleCount a
  let x := degreeData C d S e N
  let y := pairT e (coefficient C d e)
  let B := initialBound C (succ d)
  have rows : Γ ⊢[PRAAx] termsDistance kernel.degreeBody slotBody (succ d) x y B (unit r) := by
    ipra_enter [hin] with [he' := he, can := hc]
    let Δ := lt (var 0) (Syn.shift (succ d)) :: Γ.map Fm.shift
    let F := Syn.shift C
    let D := Syn.shift d
    let E := Syn.shift e
    let R := Syn.shift r
    let U := initialBound F (succ D)
    let j : PTm (n+1) := var 0
    have hi : Δ ⊢[PRAAx] lt j (succ D) := by
      simpa only [Δ,D,j,Syn.shift,PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt j (Syn.shift (succ d)))
    have base := degree_moment D R j E hi he'
    have pow := coefficient_norm (Γ := Δ) F D j
    have scaled := distance_mul_left (le_refl one) (by ipra_pos : Δ ⊢[PRAAx] le one (unit R)) pow base
    have raw := distance_congr
      (kernel.degree_at (Γ := Δ) F D (samples (depth D) (orbitPrecision D R)) E (sampleCount (depth D)) j).eqSymm
      ((slot_coefficient F D j E can).eqTrans (slot_at E j (coefficient F D E)).eqSymm)
      (Common.mul_one_right U) (one_mul _) scaled
    simpa only [Δ,x,y,a,r,S,N,B,F,D,E,R,j,U,Syn.shift,subst_pairT,subst_degreeData,subst_samples,subst_depth,
      subst_orbitPrecision,subst_sampleCount,subst_coefficient,subst_initialBound,GaussianCoefficientNameBounds.subst_unit,
      PTm.subst_succ] using raw
  have summed := sum_distance kernel.degreeBody slotBody (succ d) x y B (unit r) (by ipra_pos) rows
  have read := distance_congr (kernel.mean_by_degree C d S e N hC).eqSymm
    (sum_slot e (succ d) (coefficient C d e) hc he) (.eqRefl _) (.eqRefl _) summed
  exact distance_radius_mono _ _ (succ d*B) (unit r) one (unit k) (by ipra_pos) (by ipra_pos)
    (le_congr (.eqRefl _) (one_mul _).eqSymm
      (GaussianRootAdequacySchedule.binary_power_budget (coefficientBudget C d) k)) read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCauchyCoefficientMean

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticProductRows

/-! Multiplication with the ordinary integral generator. The residual
of the quadratic relation enters only through the two coefficients
of ω. This basis satisfies ω² = ω − 2310. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open SpreadNeighborCyclotomic (upperRoot binaryMesh binaryRoot omega mesh_positive order_samples)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono)
open GaussianRationalHorner (qadd qmul canonical)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative)
open GaussianRationalConjugation (point point_bound)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalReciprocal (bound_congr bounded_product_one bounded_product_one_left bounded_negative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open TerminalVacuumQuadraticSpecialization (specialize normFactor)
open TerminalVacuumQuadraticCyclotomicProduct (observation remainder operandCap)
open TerminalVacuumCyclotomicComputedProduct (paidClock)
open CyclotomicProgramTable (cyclotomicDegree cyclotomicRow)
open GaussianPolynomialMonicCompanion (rowShape)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q a p r t : PTm n}

open ComplexLogarithmRemainder (code normSq normSq_eval eval_re_code eval_im_code)
open RationalSquareRootBounds (root_lower)

def sample (lower : Bool) (t : PTm n) : PTm n :=
  if lower then point (upperRoot t) else upperRoot t

def combine (w ac ae bc be : PTm n) :=
  specialize w (qadd ac (qmul (normFactor (num 2310)) be)) (qadd (qadd ae bc) be)

theorem upper_bound (t : PTm n) :
    Γ ⊢[PRAAx] bounded (upperRoot t) (num 49) one := by
  let H := binaryMesh t
  let R := binaryRoot H
  have h : Γ ⊢[PRAAx] le one (two*H) :=
    Common.one_le_mul _ _ Common.one_le_two (mesh_positive t)
  have size : Γ ⊢[PRAAx] normSq (code (ZT.ofNat H) (ZT.ofNat R)) ≐ H*H + R*R := by
    apply deriveNat
    rw [normSq_eval]
    simp only [eval_re_code,eval_im_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  have lo : Γ ⊢[PRAAx] le (R*R) (one*num 9239*H*H) := root_lower _ _ _
  refine GaussianRationalMetric.bounded_of_cleared _ _ _ _ _ h (le_refl _)
    (GaussianRationalHorner.ofGaussian_represents _ _ h) ?_
  ipra_rw [size]
  ipra_le sl lo + 364*𝔞(H*H)

theorem sample_bound (lower : Bool) (t : PTm n) :
    Γ ⊢[PRAAx] bounded (sample lower t) (num 49) one := by
  cases lower
  · exact upper_bound t
  · exact point_bound _ _ _ (le_refl _) (upper_bound t)

theorem relation (lower : Bool) (t : PTm n) :
    let w := sample lower t
    Γ ⊢[PRAAx] distanceBounded (qsub w (qmul w w)) (naturalPoint (num 2310)) one (unit t) := by
  cases lower
  · exact (order_samples t).andE₂.andE₁
  · exact (order_samples t).andE₂.andE₂

theorem negative_norm :
    Γ ⊢[PRAAx] normFactor (num 2310 : PTm n) ≐ qnegative (naturalPoint (num 2310)) :=
  MetricTactics.qnegative_congr (GaussianEulerDecayOrder.fraction_embedding (num 2310) one (le_refl one))

theorem norm_bound : Γ ⊢[PRAAx] bounded (normFactor (num 2310 : PTm n)) (num 2310) one :=
  bound_congr negative_norm.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_negative _ _ _ (le_refl _) (GaussianNamedNaturalScale.natural_point_bound _))

private theorem algebra (w a b c e d : PTm n) :
    Γ ⊢[PRAAx] qsub (qmul (specialize w a b) (specialize w c e))
      (specialize w (qadd (qmul a c) (qmul (qnegative d) (qmul b e)))
        (qadd (qadd (qmul a e) (qmul b c)) (qmul b e))) ≐
      qmul (qmul b e) (qsub d (qsub w (qmul w w))) := by
  unfold specialize
  ipra_gauss_eq

theorem product_defect (w a b c e : PTm n) :
    Γ ⊢[PRAAx] qsub (qmul (specialize w a b) (specialize w c e))
      (combine w (qmul a c) (qmul a e) (qmul b c) (qmul b e)) ≐
      qmul (qmul b e) (qsub (naturalPoint (num 2310)) (qsub w (qmul w w))) := by
  exact (GaussianRationalSyntheticDivision.qsub_congr (.eqRefl _)
    (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr negative_norm (.eqRefl _))) (.eqRefl _))).eqTrans
    (algebra w a b c e (naturalPoint (num 2310)))

theorem direct_product (lower : Bool) (a b c e A E t : PTm n)
    (hb : Γ ⊢[PRAAx] bounded b A one) (he : Γ ⊢[PRAAx] bounded e E one) :
    let w := sample lower t
    Γ ⊢[PRAAx] distanceBounded (qmul (specialize w a b) (specialize w c e))
      (combine w (qmul a c) (qmul a e) (qmul b c) (qmul b e)) (A*E) (unit t) := by
  have h := unit_positive (Γ := Γ) t
  have err := GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ h (relation lower t)
  exact bound_congr (product_defect _ _ _ _ _).eqSymm (Common.mul_one_right _) (.eqRefl _)
    (bounded_product_one_left h (bounded_product_one hb he) err)

#print axioms sample_bound
#print axioms direct_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation

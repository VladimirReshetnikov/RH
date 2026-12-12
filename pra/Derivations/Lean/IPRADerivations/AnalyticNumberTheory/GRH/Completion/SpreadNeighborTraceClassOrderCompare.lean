import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderRows

/-! A single phase clock pays all four monic products, with
the same error at every residue and either quadratic conjugate. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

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

open TerminalVacuumCyclotomicMultiplication (coefficients)

def price (P H L : PTm n) :=
  operandCap P H * operandCap P L + ((one+num 2310) + num 49*(one+one+one))

def phaseFloor (P G H K L t : PTm n) :=
  paidClock P G K t + paidClock P G L t + paidClock P H K t + paidClock P H L t

theorem operand (p a G : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] bounded (observation q p a G) (operandCap q G) one := by
  have hm := CyclotomicCompositeValues.phi_degree_positive q hq
  have len := (GaussianPolynomialMonicCompanion.values_length (Γ := Γ)
    (RationalRowSpanGaussianEmbedding.matrix G (cyclotomicDegree q) one) (cyclotomicDegree q)
      (RationalGaussianEmbedding.embed RationalGaussianEmbedding.scalarZero)).eqTrans (Common.pos_of_one_le hm)
  exact TerminalVacuumCyclotomicComputedProduct.observation_bound _ _ p q a len hq

theorem reduce_combine (lower : Bool) (t x y z u x' y' z' u' : PTm n)
    (hx : Γ ⊢[PRAAx] distanceBounded x x' one (unit t))
    (hy : Γ ⊢[PRAAx] distanceBounded y y' one (unit t))
    (hz : Γ ⊢[PRAAx] distanceBounded z z' one (unit t))
    (hu : Γ ⊢[PRAAx] distanceBounded u u' one (unit t)) :
    let w := sample lower t
    Γ ⊢[PRAAx] distanceBounded (combine w x y z u) (combine w x' y' z' u')
      ((one+num 2310) + num 49*(one+one+one)) (unit t) := by
  have h := unit_positive (Γ := Γ) t
  have c := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ h hx (distance_mul_left_one h norm_bound hu)
  have b := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ h
    (GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ h hy hz) hu
  exact distance_congr (.eqRefl _) (.eqRefl _)
    (congrAdd (congrAdd (.eqRefl _) (Common.mul_one_right _)) (.eqRefl _)) (.eqRefl _)
    (GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ h c (distance_mul_left_one h (sample_bound lower t) b))

theorem compare (lower : Bool) (b G H K L p a t : PTm n)
    (ha : Γ ⊢[PRAAx] gcd (succ b) a ≐ one)
    (late : Γ ⊢[PRAAx] le (phaseFloor (succ b) G H K L t) p) :
    let P := succ b
    let obs := value P p a (sample lower t)
    Γ ⊢[PRAAx] distanceBounded (qmul (obs G H) (obs K L))
      (obs (constant P G H K L) (linear P G H K L)) (price P H L) (unit t) := by
  intro P _
  let read := observation P p a
  let C := phaseFloor P G H K L t
  have h := Common.one_le_succ (Γ := Γ) b
  have first := direct_product lower (read G) (read H) (read K) (read L) _ _ t
    (operand p a H h) (operand p a L h)
  have reduce (X Y : PTm n) (cost : Γ ⊢[PRAAx] le (paidClock P X Y t) C) :
      Γ ⊢[PRAAx] distanceBounded (qmul (read X) (read Y)) (read (remainder P X Y)) one (unit t) :=
    TerminalVacuumCyclotomicComputedProduct.observed_product_dyadic b X Y p a t ha (le_trans cost late)
  have second := reduce_combine lower t _ _ _ _ _ _ _ _
    (reduce G K (by unfold C phaseFloor; ipra_le!)) (reduce G L (by unfold C phaseFloor; ipra_le!))
    (reduce H K (by unfold C phaseFloor; ipra_le!)) (reduce H L (by unfold C phaseFloor; ipra_le!))
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive t) first
    (distance_congr (.eqRefl _) (product_read G H K L p a (sample lower t) h).eqSymm
      (.eqRefl _) (.eqRefl _) second)

#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation

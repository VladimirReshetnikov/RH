import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticSpecialization
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicComputedProduct
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScale

/-! Native multiplication in the relative cyclotomic chart uses four
actual rational monic remainders and the signed quadratic relation. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticCyclotomicProduct

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicProgramTable (cyclotomicDegree cyclotomicRow)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open RationalMonicSplitProduct (productRemainder)
open TerminalVacuumCyclotomicComputedProduct (paidClock observationCap observation_bound)
open TerminalVacuumCyclotomicMultiplication (coefficients)
open TerminalVacuumQuadraticGaussBasis (gauss_bound radius)
open TerminalVacuumQuadraticGaussSquare (squareClock)
open TerminalVacuumQuadraticSpecialization (specialize product normFactor)
open TwistThetaOrdinaryGaussRows (gaussSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observation (P p a G : PTm n) :=
  TerminalVacuumCyclotomicMultiplication.observation G (cyclotomicDegree P) p P a

def remainder (P G H : PTm n) := productRemainder (cyclotomicRow P) G H (cyclotomicDegree P)

def clock (P d G H K L t : PTm n) :=
  squareClock d (unit t)+paidClock P G K t+paidClock P G L t+paidClock P H K t+paidClock P H L t

def operandCap (P G : PTm n) :=
  observationCap (coefficients G (cyclotomicDegree P)) (pred (cyclotomicDegree P))

def error (P d H L : PTm n) := operandCap P H*operandCap P L+((one+d)+radius d*(one+one))

def result (P d p a G H K L : PTm n) :=
  product d (gaussSum d p) (observation P p a (remainder P G K))
    (observation P p a (remainder P G L)) (observation P p a (remainder P H K))
    (observation P p a (remainder P H L))

private theorem operand_bound (P p a G : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] bounded (observation P p a G) (operandCap P G) one := by
  let m := cyclotomicDegree P
  have hm := CyclotomicCompositeValues.phi_degree_positive P hP
  have len : Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.SequenceComposition.length (coefficients G m) ≐ succ (pred m) :=
    (GaussianPolynomialMonicCompanion.values_length _ _ _).eqTrans (Common.pos_of_one_le hm)
  exact observation_bound _ _ p P a len hP

private theorem negative_prime_bound (d : PTm n) :
    Γ ⊢[PRAAx] bounded (normFactor d) d one := by
  have e := GaussianEulerDecayOrder.fraction_embedding (Γ := Γ) d one (le_refl one)
  have h := bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) (GaussianNamedNaturalScale.natural_point_bound d)
  exact bounded_negative _ _ _ (le_refl one) h

/-- A common computed phase clock funds the four scalar remainder
comparisons and the actual Gauss square in the relative product. -/
theorem observed_product (b d p a G H K L t : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (unitAct : Γ ⊢[PRAAx] gcd (succ b) a ≐ one)
    (late : Γ ⊢[PRAAx] le (clock (succ b) d G H K L t) p) :
    let P := succ b
    let w := gaussSum d p
    Γ ⊢[PRAAx] distanceBounded
      (qmul (specialize w (observation P p a G) (observation P p a H))
        (specialize w (observation P p a K) (observation P p a L)))
      (result P d p a G H K L) (error P d H L) (unit t) := by
  intro P w
  let D := unit t
  let C := clock P d G H K L t
  let obs := observation P p a
  let r := remainder P
  have hD := unit_positive (Γ := Γ) t
  have hP := Common.one_le_succ (Γ := Γ) b
  have hclock : Γ ⊢[PRAAx] le C p := late
  have sq : Γ ⊢[PRAAx] le (squareClock d D) C := by unfold C D clock; ipra_le!
  have gk : Γ ⊢[PRAAx] le (paidClock P G K t) C := by unfold C clock; ipra_le!
  have gl : Γ ⊢[PRAAx] le (paidClock P G L t) C := by unfold C clock; ipra_le!
  have hk : Γ ⊢[PRAAx] le (paidClock P H K t) C := by unfold C clock; ipra_le!
  have hl : Γ ⊢[PRAAx] le (paidClock P H L t) C := by unfold C clock; ipra_le!
  have reduce (U V : PTm n) (paid : Γ ⊢[PRAAx] le (paidClock P U V t) C) :
      Γ ⊢[PRAAx] distanceBounded (qmul (obs U) (obs V)) (obs (r U V)) one D :=
    TerminalVacuumCyclotomicComputedProduct.observed_product_dyadic b U V p a t unitAct (le_trans paid hclock)
  have first := TerminalVacuumQuadraticSpecialization.observed_product d p (obs G) (obs H) (obs K) (obs L)
    (operandCap P H) (operandCap P L) D hd class7 hD
    (operand_bound P p a H hP) (operand_bound P p a L hP) (le_trans sq hclock)
  have constant := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hD (reduce G K gk)
    (distance_mul_left_one hD (negative_prime_bound d) (reduce H L hl))
  have basis := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hD (reduce G L gl) (reduce H K hk)
  have secondary := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hD constant
    (distance_mul_left_one hD (gauss_bound d p (le_trans Common.one_le_two hd.andE₁)) basis)
  have second : Γ ⊢[PRAAx] distanceBounded
      (product d w (qmul (obs G) (obs K)) (qmul (obs G) (obs L)) (qmul (obs H) (obs K)) (qmul (obs H) (obs L)))
      (result P d p a G H K L) ((one+d)+radius d*(one+one)) D :=
    distance_congr (.eqRefl _) (.eqRefl _)
      (congrAdd (congrAdd (.eqRefl one) (Common.mul_one_right d)) (.eqRefl _)) (.eqRefl _) secondary
  exact distance_triangle_same _ _ _ _ _ _ hD first second

#print axioms observed_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticCyclotomicProduct

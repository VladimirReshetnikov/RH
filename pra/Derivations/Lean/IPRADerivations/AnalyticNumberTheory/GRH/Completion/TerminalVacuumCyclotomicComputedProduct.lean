import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicNativeProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicExactness

/-! All error costs for multiplication in the cyclotomic phase chart
are computed from the stored operands and their original monic
product-remainder program. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicComputedProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open CyclotomicProgramTable (cyclotomicList cyclotomicRow cyclotomicDegree)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open RationalMonicSplitProduct (productRemainder)
open TerminalVacuumCyclotomicCofactorCap (coefficientCap subst_coefficientCap evaluationCap evaluation_bound)
open TerminalVacuumCyclotomicEvaluation (coeffBody body data subst_data observed coefficient_at body_at)
open TerminalVacuumCyclotomicMultiplication (coefficients observation)
open TerminalVacuumCyclotomicNativeProduct (clock coefficientBounds)
open TerminalVacuumCyclotomicPowers (cap)
open CyclotomicRowsProductDecomposition (productQuotient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem power_coefficient_bound (C N i : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ N) :
    Γ ⊢[PRAAx] bounded (GaussianBalancedRadiusSyntax.coefficient C N i) (coefficientCap C) one :=
  TerminalVacuumCyclotomicCofactorCap.coefficient_bound C (monus N i)
    (lt_congr (.eqRefl _) hC.eqSymm (Order.lt_succ_of_le (Common.monus_le_self N i)))

/-- The coefficient cap of a stored list pays all its power-basis
rows, even under a shared larger cap for several lists. -/
theorem coefficient_rows (C N A : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ N)
    (room : Γ ⊢[PRAAx] le (coefficientCap C) A) :
    Γ ⊢[PRAAx] summandsBounded coeffBody (succ N) (pairT C N) A one := by
  unfold summandsBounded
  ipra_enter [_hi] with [hC,room] using [subst_length,subst_coefficientCap]
  let S (a : PTm n) := Syn.shift a
  let i : PTm (n+1) := var 0
  exact bound_congr (coefficient_at (S C) (S N) i).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono_one room (power_coefficient_bound (S C) (S N) i hC))

def observationCap (C N : PTm n) := succ N*(coefficientCap C*cap)

/-- A uniform bound for the literal finite phase sum follows from its
stored coefficient mass and the native phase radius. -/
theorem observation_bound (C N p P a : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ N)
    (hP : Γ ⊢[PRAAx] le one P) : Γ ⊢[PRAAx] bounded (observed C N p P a) (observationCap C N) one := by
  refine uniform_sum_bound body (succ N) (data C N p P a) (coefficientCap C*cap) one (le_refl _) ?_
  unfold summandsBounded
  ipra_enter [_hi] with [hC,hP] using [subst_data,subst_length,subst_coefficientCap,
    TerminalVacuumCyclotomicPowers.cap,pw,PTm.subst_num]
  let S (a : PTm n) := Syn.shift a
  let i : PTm (n+1) := var 0
  let r := rem (S a*i) (S P)
  have range := (div_mod_at (x := S a*i) (Common.pos_of_one_le hP)).andE₂
  have phase := CharacterRootWrappedProduct.root_sample_bounded (S p) (S P) r hP (le_of_lt range)
  exact bound_congr (body_at (S C) (S N) (S p) (S P) (S a) i).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one (power_coefficient_bound (S C) (S N) i hC) phase)

def coefficientBudget (F G H m : PTm n) :=
  coefficientCap (coefficients G m)+coefficientCap (coefficients H m)+
    coefficientCap (coefficients (productRemainder F G H m) m)

def productCost (F G H m : PTm n) :=
  let N := pred m
  let E := succ N*coefficientBudget F G H m
  observationCap (coefficients H m) N*E+evaluationCap (coefficients G m)*E+
    evaluationCap (productQuotient F G H m)+E

/-- Unit-labelled phase sums respect the computed cyclotomic product
remainder up to the error supplied by the stored operands alone. -/
theorem observed_product (k G H p a t : PTm n)
    (unitAct : Γ ⊢[PRAAx] gcd (succ k) a ≐ one)
    (hp : Γ ⊢[PRAAx] le (clock (succ k) t) p) :
    let P := succ k
    let m := cyclotomicDegree P
    let F := cyclotomicRow P
    let R := productRemainder F G H m
    Γ ⊢[PRAAx] distanceBounded (qmul (observation G m p P a) (observation H m p P a))
      (observation R m p P a) (productCost F G H m) (unit t) := by
  intro P m F R
  let N := pred m
  let A := coefficientBudget F G H m
  let U := evaluationCap (coefficients G m)
  let V := observationCap (coefficients H m) N
  let Q := evaluationCap (productQuotient F G H m)
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ k
  have hm := CyclotomicCompositeValues.phi_degree_positive P hP
  have len (K : PTm n) : Γ ⊢[PRAAx] length (coefficients K m) ≐ succ N :=
    (GaussianPolynomialMonicCompanion.values_length _ _ _).eqTrans (Common.pos_of_one_le hm)
  have radius : Γ ⊢[PRAAx] bounded (observation H m p P a) V one :=
    observation_bound (coefficients H m) N p P a (len H) hP
  have gc : Γ ⊢[PRAAx] coefficientBounds G m A :=
    coefficient_rows (coefficients G m) N A (len G) (le_trans (le_add_right _ _) (le_add_right _ _))
  have hc : Γ ⊢[PRAAx] coefficientBounds H m A :=
    coefficient_rows (coefficients H m) N A (len H) (le_trans (le_add_left _ _) (le_add_right _ _))
  have rc : Γ ⊢[PRAAx] coefficientBounds R m A :=
    coefficient_rows (coefficients R m) N A (len R) (le_add_left _ _)
  exact TerminalVacuumCyclotomicNativeProduct.observed_product k G H p a t A Q U V unitAct hp
    (TerminalVacuumCyclotomicExactness.exact_through P)
    (evaluation_bound (productQuotient F G H m) p P a hP) (evaluation_bound (coefficients G m) p P a hP)
    radius gc hc rc

/-- Price the computed numerator in the precision clock to retain a
unit numerator in the observed product comparison. -/
def paidClock (P G H t : PTm n) :=
  clock P (t+binaryLength (productCost (cyclotomicRow P) G H (cyclotomicDegree P)))

theorem observed_product_dyadic (k G H p a t : PTm n)
    (unitAct : Γ ⊢[PRAAx] gcd (succ k) a ≐ one)
    (hp : Γ ⊢[PRAAx] le (paidClock (succ k) G H t) p) :
    let P := succ k
    let m := cyclotomicDegree P
    let F := cyclotomicRow P
    let R := productRemainder F G H m
    Γ ⊢[PRAAx] distanceBounded (qmul (observation G m p P a) (observation H m p P a))
      (observation R m p P a) one (unit t) := by
  intro P m F R
  let A := productCost F G H m
  let b := binaryLength A
  let s := t+b
  have read : Γ ⊢[PRAAx] unit b*unit t ≐ one*unit s :=
    (mul_comm _ _).eqTrans ((pw_add two t b).eqSymm.eqTrans (one_mul _).eqSymm)
  have paid := le_congr (.eqRefl _) read (mul_le_mul_right (unit t) (binary_length_correct A).andE₁)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive s) (unit_positive t) paid (observed_product k G H p a s unitAct hp)

#print axioms coefficient_rows
#print axioms observation_bound
#print axioms observed_product
#print axioms observed_product_dyadic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicComputedProduct

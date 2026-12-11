import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Trigonometry.Arctangent.Turns.GaussianArctangentIntegerTurn
import IPRADerivations.Analysis.Trigonometry.Arctangent.Turns.GaussianArctangentNamedPhase
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianCyclicExponentialGroup

/-! The original Gaussian exponential at an unrestricted rational angle
agrees with the actual cyclic root at its remainder. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianCyclicUnwrappedPhase

open_ipra
open ComplexLogarithmRemainder (scale oneCode normSq normSq_scale normSq_one)
open GaussianArctangentExponentialPeriod (fullTurnF fullTurnData fullTurnRadius original_full_turn_input)
open GaussianArctangentIntegerTurn (integer_turn_translation)
open GaussianArctangentNamedPhase (natural_angle_cross)
open GaussianBoundedConstantProductName (ordinary_product_identity)
open GaussianBoundedIntegerExponentialStages (scaledF stageData radius)
open GaussianCyclicExponentialGroup (coefficient_add coefficient_congr)
open GaussianCyclicExponentialRoots (angleF angleData angle_input coefficient coefficient_bound rootF rootData)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianNameArithmetic (addF addData add_fast add_equivalent multiplyF multiplyData multiply_fast multiply_equivalent)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm cross_to_diagonal diagonal_refl)
open GaussianRadiusExponentialName (input boundedSamples nameF sample bounded_samples_at)
open GaussianRationalHorner (qadd canonical_unique ofGaussian_canonical ofGaussian_represents represents_rescale represents_congr)
open GaussianRationalMetric (bounded bounded_of_cleared)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianRationalReciprocal (bounded_product_one bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRootAlgebra (equal equal_of_values re_scale im_scale re_one im_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unwrappedData (A P T x : PTm n) : PTm n :=
  GaussianBoundedConstantProductName.data T (coefficient A P) (fullTurnData x)

def unwrappedRadius (T : PTm n) : PTm n := T*fullTurnRadius

def unwrapped (p A P T x : PTm n) : PTm n := sample angleF (unwrappedRadius T) p (unwrappedData A P T x)

ipra_subst unwrappedData [fullTurnData, GaussianArctangentExponentialPeriod.twiceData]
ipra_subst unwrappedRadius [fullTurnRadius, GaussianArctangentExponentialPeriod.twiceRadius,
  GaussianArctangentQuarterExponential.radius]
ipra_subst unwrapped

theorem coefficient_bound_wide (A P T : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (cap : Γ ⊢[PRAAx] le A (T*P)) : Γ ⊢[PRAAx] bounded (coefficient A P) T one := by
  let a := scale A oneCode
  have eq : Γ ⊢[PRAAx] normSq a ≐ A*A :=
    (normSq_scale A oneCode).eqTrans ((congrMul (.eqRefl _) normSq_one).eqTrans (by ipra_ring))
  apply bounded_of_cleared _ a P T one hP (le_refl one) (ofGaussian_represents _ _ hP)
  exact le_congr (by ipra_lc -natEq eq) (by ipra_ring) (Common.mul_le_mul cap cap)

theorem unwrapped_input (A P T x : PTm n) (hP : Γ ⊢[PRAAx] le one P) (cap : Γ ⊢[PRAAx] le A (T*P)) :
    Γ ⊢[PRAAx] input angleF (unwrappedRadius T) (unwrappedData A P T x) := by
  refine .andI (GaussianBoundedConstantProductName.name_regular _ _ _ _
    (.andI (original_full_turn_input x).andE₁ (coefficient_bound_wide A P T hP cap))) ?_
  ipra_enter with [hP, cap] using [boundedSamples, Syn.shift, subst_unwrappedData, subst_unwrappedRadius, PTm.subst_mul]
  let sh (u : PTm n) := Syn.shift u
  let a := coefficient (sh A) (sh P)
  let y := fullTurnData (sh x)
  have h := original_full_turn_input (Γ := (Γ.map Fm.shift)) (sh x)
  have prod := bounded_product_one (coefficient_bound_wide (sh A) (sh P) (sh T) hP cap)
    (bounded_samples_at fullTurnF fullTurnRadius y (GaussianBoundedConstantProductName.clock (var 0) (sh T)) h.andE₂)
  exact bound_congr (GaussianBoundedConstantProductName.sample_at fullTurnF (var 0) (sh T) a y).eqSymm
    (.eqRefl _) (.eqRefl _) prod

private theorem coefficient_integer (E P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] coefficient (E*P) P ≐ naturalPoint E := by
  let w := scale (E*P) oneCode
  have e : Γ ⊢[PRAAx] equal (scale P (scale E oneCode)) w := by
    unfold w
    apply equal_of_values <;> simp only [re_scale, im_scale, re_one, im_one] <;> ipra_simps <;> ring
  have rep := represents_rescale (naturalPoint E) (scale E oneCode) one P (natural_point_represents (Γ := Γ) E)
  exact canonical_unique _ _ w P (ofGaussian_canonical _ _ hP) (ofGaussian_canonical _ _ (le_refl one)) hP
    (ofGaussian_represents _ _ hP) (represents_congr (.eqRefl _) e (one_mul P) rep)

private theorem angle_decomposition (A P T x : PTm n) (hP : Γ ⊢[PRAAx] le one P) (cap : Γ ⊢[PRAAx] le A (T*P)) :
    let r := rem A P
    let E := quo A P
    let g := scaledF fullTurnF
    let y := stageData E E (fullTurnData x)
    Γ ⊢[PRAAx] crossEquivalent angleF (addF angleF g) (unwrappedData A P T x) (addData (angleData r P x) y) := by
  intro r E g y
  let Z := fullTurnData x
  let v := coefficient A P
  let w := coefficient r P
  let e := naturalPoint E
  have division := div_mod_at (x := A) (Common.pos_of_one_le hP)
  have hr : Γ ⊢[PRAAx] GaussianCyclicExponentialRoots.source r P := .andI hP (le_of_lt division.andE₂)
  have sum : Γ ⊢[PRAAx] qadd w e ≐ v := by
    have eq : Γ ⊢[PRAAx] r+E*P ≐ A := by ipra_lc -natEq division.andE₁
    exact (qadd_congr (.eqRefl _) (coefficient_integer E P hP).eqSymm).eqTrans
      ((coefficient_add r (E*P) P hP).eqTrans (coefficient_congr P eq))
  have size := original_full_turn_input (Γ := Γ) x
  have ha := ordinary_product_identity fullTurnF T v Z (.andI size.andE₁ (coefficient_bound_wide A P T hP cap))
  have hc := ordinary_product_identity fullTurnF one w Z (.andI size.andE₁ (coefficient_bound r P hr))
  have consts := cross_trans _ _ _ _ _ _ (NameTactics.constant_eq_cross sum.eqSymm)
    (cross_symm _ _ _ _ (NameTactics.constant_add_cross w e))
  have split := multiply_equivalent constantF (addF constantF constantF) fullTurnF fullTurnF v (addData w e) Z Z
    (constant_regular v) (add_fast _ _ _ _ (constant_regular w) (constant_regular e)) size.andE₁ size.andE₁
    (cross_to_diagonal _ _ _ _ consts) (diagonal_refl _ _)
  have distribute := GaussianNameRingLaws.right_distributive constantF constantF fullTurnF w e Z
    (constant_regular w) (constant_regular e) size.andE₁
  have turn := cross_trans _ _ _ _ _ _
    (GaussianNameRingLaws.multiply_commutative constantF fullTurnF e Z (constant_regular e) size.andE₁)
    (natural_angle_cross E x)
  let C := multiplyF constantF fullTurnF
  have fix := add_equivalent C angleF C g (multiplyData constantF fullTurnF w Z) (angleData r P x)
    (multiplyData constantF fullTurnF e Z) y (multiply_fast _ _ _ _ (constant_regular w) size.andE₁)
    (angle_input r P x hr).andE₁ (multiply_fast _ _ _ _ (constant_regular e) size.andE₁)
    (GaussianNamedNaturalScale.name_regular fullTurnF E E fullTurnRadius Z size (le_refl _))
    (cross_to_diagonal _ _ _ _ (cross_symm _ _ _ _ hc)) (cross_to_diagonal _ _ _ _ turn)
  exact cross_trans _ _ _ _ _ _ ha (cross_trans _ _ _ _ _ _ split (cross_trans _ _ _ _ _ _ distribute fix))

/-- Removing the integer quotient of a rational turn gives exactly
the cyclic root name at the original remainder. -/
theorem wrap_cross (A P T x : PTm n) (hP : Γ ⊢[PRAAx] le one P) (cap : Γ ⊢[PRAAx] le A (T*P)) :
    Γ ⊢[PRAAx] crossEquivalent (nameF angleF) rootF
      (GaussianRadiusExponentialName.data (unwrappedRadius T) (unwrappedData A P T x)) (rootData (rem A P) P x) := by
  let r := rem A P
  let E := quo A P
  let g := scaledF fullTurnF
  let y := stageData E E (fullTurnData x)
  let S := fullTurnRadius+radius E fullTurnRadius
  let u := angleData r P x
  have hR : Γ ⊢[PRAAx] le one (fullTurnRadius : PTm n) := by
    unfold fullTurnRadius GaussianArctangentExponentialPeriod.twiceRadius GaussianArctangentQuarterExponential.radius
    ipra_le 7
  have root : Γ ⊢[PRAAx] input angleF fullTurnRadius u :=
    angle_input r P x (.andI hP (le_of_lt (div_mod_at (x := A) (Common.pos_of_one_le hP)).andE₂))
  have turn : Γ ⊢[PRAAx] input g (radius E fullTurnRadius) y :=
    GaussianNamedNaturalScale.exponential_input fullTurnF E E fullTurnRadius (fullTurnData x) (original_full_turn_input x) (le_refl _)
  have sum := GaussianExponentialReference.add_input angleF g S u y
    (GaussianArctangentExponentialPeriod.enlarge_input _ _ _ _ root (le_add_right _ _))
    (GaussianArctangentExponentialPeriod.enlarge_input _ _ _ _ turn (le_add_left _ _))
  have first := GaussianExponentialRadiusIndependence.independent_radii_proper angleF (addF angleF g)
    (unwrappedRadius T) (S+S) (unwrappedData A P T x) (addData u y) (unwrapped_input A P T x hP cap) sum
    (angle_decomposition A P T x hP cap)
  exact cross_trans _ _ _ _ _ _ first (integer_turn_translation angleF fullTurnRadius u E x hR root)

#print axioms wrap_cross

end LeanProofs.IPRA.Analysis.GaussianCyclicUnwrappedPhase

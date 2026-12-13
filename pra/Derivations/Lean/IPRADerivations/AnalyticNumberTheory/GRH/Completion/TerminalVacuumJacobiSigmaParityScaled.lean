import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityBalance

/-! Evaluate the Plücker relation at one clock and preserve it after scaling all six rational observations by the same bounded factor. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityScaled

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono
  distance_radius_mono_den norm_from_distance_same)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_fast product_distance
  addF addData add_fast)
open GaussianNameBounds (U sample_bound)
open GaussianNameEquivalence (point_at_later crossEquivalent cross_trans cross_symm cross_diagonal_at)
open GaussianNameRingLaws (multiply_sample_error add_sample_error)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalReciprocal (bounded_product_one)
open GaussianNameRingLaws (negativeF negativeData three)
open TerminalVacuumJacobiSigmaParityMinor (minor minorF)
open TerminalVacuumJacobiSigmaParityBalance (prodF prod leftF lhs balance relation left_name)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def products (a b c d : PTm n) := qadd (qmul a b) (qmul c d)

def rawCost (f : PR 2) (a b c d e h : PTm n) :=
  (GaussianNameRingLaws.three+((multiplyModulus f f a b+one)+(multiplyModulus f f c d+one)))+
    (two+(multiplyModulus f f e h+one))

theorem rational (f : PR 2) (a b c d e h j : PTm n)
    (ha : Γ ⊢[PRAAx] pointCN f a) (hb : Γ ⊢[PRAAx] pointCN f b)
    (hc : Γ ⊢[PRAAx] pointCN f c) (hd : Γ ⊢[PRAAx] pointCN f d)
    (he : Γ ⊢[PRAAx] pointCN f e) (hh : Γ ⊢[PRAAx] pointCN f h)
    (eq : Γ ⊢[PRAAx] balance f a b c d e h) :
    Γ ⊢[PRAAx] distanceBounded (products (ap2 f j a) (ap2 f j b) (ap2 f j c) (ap2 f j d))
      (qmul (ap2 f j e) (ap2 f j h)) (rawCost f a b c d e h) (unit j) := by
  have u := unit_positive (Γ := Γ) j
  have s := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ u
    (multiply_sample_error _ _ _ _ j ha hb) (multiply_sample_error _ _ _ _ j hc hd)
  have l := distance_triangle_same _ _ _ _ _ _ u (add_sample_error _ _ _ _ j
    (multiply_fast _ _ _ _ ha hb) (multiply_fast _ _ _ _ hc hd)) s
  have r := distance_triangle_same _ _ _ _ _ _ u (cross_diagonal_at j eq)
    (multiply_sample_error _ _ _ _ j he hh)
  exact distance_triangle_same _ _ _ _ _ _ u (distance_symmetric _ _ _ _ u l) r

theorem scale (a b c d e h z C m : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z C one)
    (eq : Γ ⊢[PRAAx] distanceBounded (products a b c d) (qmul e h) one (unit m)) :
    Γ ⊢[PRAAx] distanceBounded (products (qmul z a) (qmul z b) (qmul z c) (qmul z d))
      (qmul (qmul z e) (qmul z h)) (C*C*one) (unit m) := by
  have t := distance_mul_left_one (unit_positive _) (bounded_product_one hz hz) eq
  refine distance_congr ?_ (qmul_shuffle _ _ _ _) (.eqRefl _) (.eqRefl _) t
  unfold products
  ipra_gauss_eq

theorem scaled (f : PR 2) (a b c d e h z C m j : PTm n)
    (ha : Γ ⊢[PRAAx] pointCN f a) (hb : Γ ⊢[PRAAx] pointCN f b)
    (hc : Γ ⊢[PRAAx] pointCN f c) (hd : Γ ⊢[PRAAx] pointCN f d)
    (he : Γ ⊢[PRAAx] pointCN f e) (hh : Γ ⊢[PRAAx] pointCN f h)
    (eq : Γ ⊢[PRAAx] balance f a b c d e h)
    (hz : Γ ⊢[PRAAx] bounded z C one)
    (hj : Γ ⊢[PRAAx] le (rawCost f a b c d e h+m) j) :
    Γ ⊢[PRAAx] distanceBounded
      (products (qmul z (ap2 f j a)) (qmul z (ap2 f j b)) (qmul z (ap2 f j c)) (qmul z (ap2 f j d)))
      (qmul (qmul z (ap2 f j e)) (qmul z (ap2 f j h))) (C*C*one) (unit m) :=
  scale _ _ _ _ _ _ _ _ _ hz (TerminalVacuumJacobiSigmaParityStability.narrow _ _ _ _ _ hj
    (rational _ _ _ _ _ _ _ _ ha hb hc hd he hh eq))

#print axioms rational
#print axioms scale
#print axioms scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityScaled

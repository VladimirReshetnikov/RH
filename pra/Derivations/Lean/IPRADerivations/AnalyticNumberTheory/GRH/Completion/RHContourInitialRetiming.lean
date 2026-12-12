import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourPrefixExtension
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightVaryingMomentRetiming

/-! Compare normalized prime prefixes at two Euler observation
clocks. The twist, the modulus and the cutoff are unchanged.
After normalizing, only the logarithmic weight varies. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialRetiming

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderHarmonicBound (SmoothingData twisted_residue_le_two)
open PrimeRemainderMellinPrimeRows
  (primeRow normalizedBody panelMass source_mass_positive normalizedPrefix split_prime_row normalize_natural_sum)
open PrimeRemainderMellinPrimeTranspose (first_radius_zero)
open PrimeRemainderMellinPrimeWeight (normalized_prime_at_euler_clock)
open PrimeRemainderRationalCutoffMonotonicity (body parameters subst_parameters)
open PrincipalRightVaryingMomentRetiming (log_weight_later)
open RetainedEulerWeightedProduct (logWeight)
open RHContourPrefixExtension (subst_panelMass)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem logs (p q i m : PTm n) (hp : Γ ⊢[PRAAx] le m p) (hq : Γ ⊢[PRAAx] le m q) :
    Γ ⊢[PRAAx] distanceBounded (logWeight p i) (logWeight q i) two (unit m) := by
  ipra_rcases le_total p q as first | second with [hp,hq]
  · exact distance_symmetric _ _ _ _ (unit_positive _) (log_weight_later p q i m hp first)
  · exact log_weight_later q p i m hq second

variable (s : SmoothingData) (M H : PTm 1)

def replace : SmoothingData := { s with mesh := M, horizon := H }

def ready (x p q m : PTm n) : Fm PTm n :=
  let T := scalarAt s.cutoff x
  le m p ⋏ le m q ⋏
  scalarAt s.mesh x ≐ GammaEulerConstantName.mesh p ⋏ scalarAt M x ≐ GammaEulerConstantName.mesh q ⋏
  le (GammaEulerConstantName.mesh p*T) (scalarAt s.horizon x) ⋏
  le (GammaEulerConstantName.mesh q*T) (scalarAt H x)

ipra_subst ready [subst_scalarAt,GammaEulerConstantName.mesh]

theorem prime (i x p q m : PTm n) (h : Γ ⊢[PRAAx] ready s M H x p q m)
    (hi : Γ ⊢[PRAAx] le one i) (ht : Γ ⊢[PRAAx] le i (scalarAt s.cutoff x)) :
    Γ ⊢[PRAAx] distanceBounded (primeRow s i x) (primeRow (replace s M H) i x) (num 4) (unit m) := by
  unfold ready at h
  ipra_rcases h as ⟨hp,hq,mp,mq,ep,eq⟩
  have left := normalized_prime_at_euler_clock s p i x hi ht mp (le_trans (mul_le_mul_left _ ht) ep)
  have right := normalized_prime_at_euler_clock (replace s M H) q i x hi ht mq (le_trans (mul_le_mul_left _ ht) eq)
  have bound := GaussianCoefficientNameBounds.bounded_radius_mono_one
    (twisted_residue_le_two (Γ := Γ) (scalarAt s.twist x) (scalarAt s.modulus x) i) (natural_point_bound _)
  exact distance_congr left.eqSymm right.eqSymm (by ipra_ring) (.eqRefl _)
    (distance_mul_left_one (unit_positive m) bound (logs p q i m hp hq))

theorem row (i x a b p q m : PTm n) (h : Γ ⊢[PRAAx] ready s M H x p q m)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (ht : Γ ⊢[PRAAx] le i (scalarAt s.cutoff x)) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 (normalizedBody (body (arithmeticCoefficient s))) i (pairT (parameters one a b x) (panelMass s a b x)))
      (inst2 (normalizedBody (body (arithmeticCoefficient (replace s M H)))) i
        (pairT (parameters one a b x) (panelMass (replace s M H) a b x))) (num 4) (b*unit m) := by
  have hu := unit_positive (Γ := Γ) m
  ipra_rcases zero_or_succ i as hz | hi with [h,ha,hb,ht,hu]
  · ipra_rw [hz]
    have den := positive_product _ _ hb hu
    exact distance_congr (first_radius_zero s a b x ha hb).eqSymm
      (first_radius_zero (replace s M H) a b x ha hb).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same den (zero_le _) (distance_refl_zero _ _ den))
  · have pos := Common.one_le_of_pos hi
    have den := positive_product _ _ (positive_product _ _ ha pos) hb
    have bound : _ ⊢[PRAAx] bounded (radiusPoint (monus a (b*i)) (a*i*b)) one b :=
      bounded_radius_mono _ _ _ _ _ den hb
        (by ipra_le! with [mul_le_mul_right b (Common.monus_le_self a (b*i)),mul_le_mul_left (a*b) pos])
        (radius_bounded _ _ den)
    have e (t : SmoothingData) := (split_prime_row t a b i x ha hb pos).eqTrans (qmul_commutative _ _)
    exact distance_congr (e s).eqSymm (e (replace s M H)).eqSymm (one_mul _) (.eqRefl _)
      (distance_mul_left hb hu bound (prime s M H i x p q m h pos ht))

theorem prefix_distance (x a b k p q m : PTm n) (h : Γ ⊢[PRAAx] ready s M H x p q m)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hk : Γ ⊢[PRAAx] le k (scalarAt s.cutoff x)) :
    Γ ⊢[PRAAx] distanceBounded (normalizedPrefix s a b k x) (normalizedPrefix (replace s M H) a b k x)
      (succ k*num 4) (b*unit m) := by
  have read (t : SmoothingData) :=
    normalize_natural_sum (body (arithmeticCoefficient t)) (succ k) (parameters one a b x)
      (panelMass t a b x) (positive_product _ _ (positive_product _ _ (source_mass_positive t x) ha) hb)
  refine distance_congr (read s) (read (replace s M H)) (.eqRefl _) (.eqRefl _) ?_
  ipra_qsum_dist (num 4) (b*unit m) [hi] with [h,ha,hb,hk] using [subst_parameters,subst_panelMass,subst_scalarAt]
  ipra_scope i sh Δ shifting [x,a,b,p,q,m]
  exact row s M H i x' a' b' p' q' m' h ha hb (le_trans (Order.le_of_lt_succ hi) hk)

#print axioms prime
#print axioms prefix_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialRetiming

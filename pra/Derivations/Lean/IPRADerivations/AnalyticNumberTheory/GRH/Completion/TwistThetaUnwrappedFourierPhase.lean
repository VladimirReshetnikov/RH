import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianCyclicUnwrappedPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCyclicFourierPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMachinFourierPhase

/-! On an arbitrary bounded rational spatial grid, the wrapped sampled
Machin root agrees with the original unwrapped imaginary Fourier name. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaUnwrappedFourierPhase

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianArctangentExponentialPeriod (fullTurnF fullTurnData)
open GaussianBoundedConstantProductName (clock sample_at)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (dyadic_monotone)
open GaussianCyclicExponentialRoots (angleF coefficient rootF rootData)
open GaussianCyclicUnwrappedPhase (unwrappedData subst_unwrappedData unwrappedRadius unwrapped_input wrap_cross)
open GaussianFastValueCut (exponent query_budget)
open GaussianFourierDriftFactorization (point_scale)
open GaussianFourierPhasePoint (point point_bound subst_point)
open GaussianNameEquivalence (crossEquivalent cross_at cross_symm cross_trans point_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same distance_two_errors_same)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TwistThetaCyclicFourierPhase (full_turn_at)
open TwistThetaFrozenFourierPhase (originalPhase frozen_fourier_phase)
open TwistThetaMachinFourierPhase (machin_gamma_root_distance)
open TwistThetaPiFrozenArgument (frozen piF scaleF scaleRadius scaledData scaled_input subst_scaledData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

private theorem angle_frozen_at (p A P T x : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    let h := exponent two (exponent two (clock p T))
    Γ ⊢[PRAAx] ap2 angleF p (unwrappedData A P T x) ≐ frozen h (point false (two*A) P) := by
  intro h
  let u : PTm n := point false two one
  let v := coefficient A P
  let π := ap2 piF h zero
  have product : Γ ⊢[PRAAx] qmul v u ≐ point false (two*A) P :=
    (qmul_commutative v u).eqTrans ((point_scale false two one A P (le_refl one) hP).eqTrans (by
      ipra_congr (point false (var 0) (var 1) : PTm 2) with [.eqRefl _, one_mul P] using [subst_point]))
  exact (sample_at fullTurnF p T v (fullTurnData x)).eqTrans
    ((qmul_congr (.eqRefl v) (full_turn_at (clock p T) x)).eqTrans
      ((qmul_associative v u π).eqSymm.eqTrans (qmul_congr product (.eqRefl π))))

private theorem phase_cap (A P T : PTm n) (hP : Γ ⊢[PRAAx] le one P) (cap : Γ ⊢[PRAAx] le A (T*P)) :
    Γ ⊢[PRAAx] bounded (point false (two*A) P) (two*T) one :=
  point_bound false (two*A) P (two*T) one hP (le_refl one)
    (le_congr (one_mul _).eqSymm (by ipra_ring) (mul_le_mul_left two cap))

private theorem angle_at_precisions (p q A P T x : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (cap : Γ ⊢[PRAAx] le A (T*P)) : Γ ⊢[PRAAx]
    distanceBounded (ap2 angleF p (unwrappedData A P T x))
      (ap2 scaleF q (scaledData (two*T) (point false (two*A) P) x)) (unit p+unit q) (unit p*unit q) := by
  let z := point false (two*A) P
  let a := clock p T
  let u := exponent two a
  let h := exponent two u
  let j := clock q (two*T)
  let H := unit h
  let J := unit j
  let U := unit p
  let V := unit q
  let B := two*T
  have raw := distance_mul_left_one (positive_product _ _ (unit_positive h) (unit_positive j)) (phase_cap A P T hP cap)
    (point_at piF x h j (GaussianGammaHalfPiName.name_regular x))
  have piData : Γ ⊢[PRAAx] ap2 piF h x ≐ ap2 piF h zero :=
    (GaussianGammaHalfPiName.sample_at h x).eqTrans (GaussianGammaHalfPiName.sample_at h zero).eqSymm
  have left := (angle_frozen_at p A P T x hP).eqTrans (qmul_congr (.eqRefl z) piData.eqSymm)
  have angle := distance_congr left.eqSymm (sample_at piF q B z x).eqSymm (.eqRefl _) (.eqRefl _) raw
  have firstPayment : Γ ⊢[PRAAx] le (T*U) (unit a) := query_budget T p
  have lastPayment : Γ ⊢[PRAAx] le (two*unit u) H := query_budget two u
  have grow : Γ ⊢[PRAAx] le (unit a) (unit u) := dyadic_monotone a u (le_add_right a _)
  have payU : Γ ⊢[PRAAx] le (B*U) H := le_trans
    (le_congr (by unfold B; ipra_ring) (.eqRefl _) (mul_le_mul_left two (le_trans firstPayment grow))) lastPayment
  have payV : Γ ⊢[PRAAx] le (B*V) J := query_budget B q
  have budget : Γ ⊢[PRAAx] le ((B*(H+J))*(U*V)) ((U+V)*(H*J)) := by
    ipra_le (𝔞 H)*(𝔞 U)*sl payV + (𝔞 J)*(𝔞 V)*sl payU
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (unit_positive h) (unit_positive j))
    (positive_product _ _ (unit_positive p) (unit_positive q)) budget angle

theorem unwrapped_pi_cross (A P T x : PTm n) (hP : Γ ⊢[PRAAx] le one P) (cap : Γ ⊢[PRAAx] le A (T*P)) :
    Γ ⊢[PRAAx] crossEquivalent (GaussianRadiusExponentialName.nameF angleF) (GaussianRadiusExponentialName.nameF scaleF)
      (GaussianRadiusExponentialName.data (unwrappedRadius T) (unwrappedData A P T x))
      (GaussianRadiusExponentialName.data (scaleRadius (two*T) x) (scaledData (two*T) (point false (two*A) P) x)) := by
  have angle : Γ ⊢[PRAAx] crossEquivalent angleF scaleF (unwrappedData A P T x) (scaledData (two*T) (point false (two*A) P) x) := by
    ipra_enter with [hP, cap] using [crossEquivalent, Syn.shift, subst_unwrappedData, subst_scaledData,
      subst_point, one, two, PTm.subst_mul, unit, pw, subst_ap2]
    let sh (u : PTm n) := Syn.shift (Syn.shift u)
    exact angle_at_precisions (var 1) (var 0) (sh A) (sh P) (sh T) (sh x) hP cap
  exact GaussianExponentialRadiusIndependence.independent_radii_proper angleF scaleF (unwrappedRadius T)
    (scaleRadius (two*T) x) (unwrappedData A P T x) (scaledData (two*T) (point false (two*A) P) x)
    (unwrapped_input A P T x hP cap) (scaled_input (two*T) (point false (two*A) P) x (phase_cap A P T hP cap)) angle

/-- The literal additive residue phase is an observation of the same
Fourier name as the unwrapped rational grid argument. -/
theorem machin_unwrapped_phase (p s A P T x y : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (cap : Γ ⊢[PRAAx] le A (T*P)) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p P (rem A P)) (originalPhase false s (two*A) P (two*T) x)
      ((one+pw (num 3) (num 8)*two)+two) (unit s) := by
  let r := rem A P
  let F := GaussianRadiusExponentialName.nameF scaleF
  let z := GaussianRadiusExponentialName.data (scaleRadius (two*T) x) (scaledData (two*T) (point false (two*A) P) x)
  have h := cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (wrap_cross A P T x hP cap)) (unwrapped_pi_cross A P T x hP cap)
  have near := distance_two_errors_same (unit_positive s) (cross_at rootF F (rootData r P x) z s s h)
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive s)
    (machin_gamma_root_distance p s P r y x hP (le_of_lt (div_mod_at (x := A) (Common.pos_of_one_le hP)).andE₂) hp) near

#print axioms machin_unwrapped_phase

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaUnwrappedFourierPhase

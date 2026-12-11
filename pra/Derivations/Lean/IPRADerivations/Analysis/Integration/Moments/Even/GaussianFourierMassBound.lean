import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierFrequencyRecurrence
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPhaseNorm

/-! The bilateral finite Fourier mass has a clock- and mesh-independent
bound on a compact physical interval. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierMassBound

open_ipra
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianEulerDecayIncrement (decay_observation_uniform_bound)
open GaussianFourierFrequencyRecurrence (mass)
open GaussianFourierGridTelescope (grid_at gridBody gridData subst_gridData)
open GaussianFourierMomentGrid (zeroMoment)
open GaussianFourierPhaseNorm (phase_bound_three)
open GaussianNameRingLaws (three)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr bounded_product_one bounded_product_one_right)
open GaussianRationalRiemannRefinement (leftSum weight_bound)
open QSumTactics (qsum_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem row_bound (negative : Bool) (i p R k b a C E N c d : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le one a)
    (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (phaseCap : Γ ⊢[PRAAx] le (k*(a+C)) (R*(b*E))) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] bounded (inst2 (gridBody false negative) i (gridData p R k b a C E N c d)) (num 9) one := by
  let A := a*N+C*i
  let B := E*N
  have hA : Γ ⊢[PRAAx] le one A := le_trans (positive_product _ _ ha hN) (le_add_right _ _)
  have hB := positive_product (Γ := Γ) E N hE hN
  have h := le_trans (le_of_lt hi) (le_refl N)
  have node : Γ ⊢[PRAAx] le A ((a+C)*N) :=
    le_congr (.eqRefl A) (by ipra_ring) (add_le_add_left (a*N) (mul_le_mul_left C h))
  have cap : Γ ⊢[PRAAx] le (k*A) (R*(b*B)) :=
    le_trans (mul_le_mul_left k node) (le_congr (by ipra_ring) (by unfold B; ipra_ring) (mul_le_mul_right N phaseCap))
  have gaussian := decay_observation_uniform_bound (c*(A*A)) (d*(B*B)) p
    (positive_product _ _ hc (positive_product _ _ hA hA)) (positive_product _ _ hd (positive_product _ _ hB hB))
  have phase := phase_bound_three negative p R (k*A) (b*B) hR (positive_product _ _ hb hB) cap
  exact bound_congr (grid_at false negative i p R k b a C E N c d).eqSymm
    (by unfold three; ipra_ring) (.eqRefl _) (bounded_product_one gaussian phase)

private theorem half_bound (negative : Bool) (p R k b a C E N c d T : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le one a)
    (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (phaseCap : Γ ⊢[PRAAx] le (k*(a+C)) (R*(b*E))) (width : Γ ⊢[PRAAx] le C (T*E)) :
    Γ ⊢[PRAAx] bounded (zeroMoment negative p R k b a C E N c d) (num 9*T) one := by
  let f := gridBody false negative
  let x := gridData p R k b a C E N c d
  let W := E*N
  have hW := positive_product (Γ := Γ) E N hE hN
  have sums : Γ ⊢[PRAAx] bounded (GaussianRationalFiniteSum.sum f N x) (N*num 9) one := by
    apply qsum_bounded f N x (num 9) one (le_refl one)
    ipra_enter [hi] with [hR, hb, ha, hE, hN, hc, hd, phaseCap] using [f, x, subst_gridData]
    let sh (t : PTm n) := Syn.shift t
    exact row_bound negative (var 0) (sh p) (sh R) (sh k) (sh b) (sh a) (sh C) (sh E) (sh N) (sh c) (sh d)
      hR hb ha hE hN hc hd phaseCap hi
  have raw := bounded_product_one_right hW (weight_bound C E N hE hN) sums
  have pay : Γ ⊢[PRAAx] le ((C*(N*num 9))*one) ((num 9*T)*W) :=
    le_congr (by ipra_ring) (by unfold W; ipra_ring) (mul_le_mul_right (N*num 9) width)
  exact bounded_radius_mono _ _ _ _ _ hW (le_refl one) pay raw

/-- The actual Fourier mass is bounded by eighteen times the physical
width cap, uniformly over grid count, clock, and admitted frequencies. -/
theorem mass_bound (p R k b a C E N c d T : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le one a)
    (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (phaseCap : Γ ⊢[PRAAx] le (k*(a+C)) (R*(b*E))) (width : Γ ⊢[PRAAx] le C (T*E)) :
    Γ ⊢[PRAAx] bounded (mass p R k b a C E N c d) (num 18*T) one :=
  bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (bounded_sum_one (half_bound false p R k b a C E N c d T hR hb ha hE hN hc hd phaseCap width)
      (half_bound true p R k b a C E N c d T hR hb ha hE hN hc hd phaseCap width))

#print axioms mass_bound

end LeanProofs.IPRA.Analysis.GaussianFourierMassBound

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenCofinalKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryOddRows

/-! All conductor residues share the even Fourier mesh. The high
spatial period may be replaced by an independently chosen fixed head
before evaluating the named spatial Gaussian observations. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenCofinalRows

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianFourierCofinalTransform (gridWithRatioPanels)
open GaussianFourierEnlargedSpatialBudget (enlargedGrid)
open GaussianFourierIntegerMesh (enlargedGridWithRatio)
open GaussianFourierPeriodization (period subst_period)
open GaussianFourierPeriodizationTail (periodization_tail)
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open TwistThetaEvenCofinalKernel (kernel_at)
open TwistThetaEvenCofinalPrefix (accuracyFloor)
open TwistThetaEvenDualKernel (kernel subst_kernel)
open TwistThetaEvenFejerCofinal (precision)
open TwistThetaFejerCofinalInputs (head modes collar)
open TwistThetaFrozenGaussianTails (spatial_parameter_ratio)
open TwistThetaNamedGaussianBilateral (subst_rootDenominator)
open TwistThetaOddModeDecay (cap)
open TwistThetaOddReciprocalPayment (charge subst_charge)
open TwistThetaOrdinaryOddRows (subst_cap)
open TwistThetaOrdinaryOddSpatialNamed (numeratorSquare denominatorSquare subst_numeratorSquare subst_denominatorSquare)
open TwistThetaPeriodizedCofinalFourier (grid phaseClock piClock)
open TwistThetaPeriodizedCofinalModels (sampleCount evaluationClock endpoint subst_sampleCount subst_evaluationClock
  subst_endpoint subst_phaseClock subst_piClock)
open TwistThetaSqrtPiSnapshot (rootDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def comparisons (p c d P K l N U V q z A B : PTm n) : Fm PTm n :=
  let sh (v : PTm n) := Syn.shift v
  let r : PTm (n+1) := var 0
  .all (lt r (sh P) ⟶ distanceBounded (period (sh p) (sh c) (sh d) (sh P) (sh K) r)
    (qmul (fraction (sh V) (sh P*sh U)) (kernel (sh P) (sh l) r (sh N) (sh U) (sh V) (sh q) (sh z)))
    (sh A) (sh B))
ipra_subst comparisons [subst_period, subst_fraction, subst_kernel, subst_distanceBounded, Syn.subst_shift, Syn.shift_subst]

def cutoff (a J c d x : PTm n) : PTm n := (grid a J c d x).cutoff
ipra_subst cutoff [grid, enlargedGrid, enlargedGridWithRatio, gridWithRatioPanels]
ipra_subst head [unit]
ipra_subst collar [unit]
ipra_subst modes [unit]
ipra_subst accuracyFloor [unit]
ipra_subst precision [TwistThetaOddFejerFunding.phaseClock, TwistThetaFejerCofinalInputs.phaseClock,
  TwistThetaGaussParseval.subst_separation_precision, subst_phasePrecisionFloor]

set_option maxHeartbeats 600000 in
theorem rows (P U V z t L F h j a l : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U)
    (time : Γ ⊢[PRAAx] le U V) (back : Γ ⊢[PRAAx] le V (L*(P*U)))
    (hL : Γ ⊢[PRAAx] le one L) (hF : Γ ⊢[PRAAx] le one F) (hj : Γ ⊢[PRAAx] le one j)
    (before : Γ ⊢[PRAAx] le F (P*j)) (tail : Γ ⊢[PRAAx] le (cap P L*unit t) F)
    (early : Γ ⊢[PRAAx] le (two*F*F*cap P L*unit t) (P*j)) :
    let J := P*j
    let c := numeratorSquare h P U
    let d := denominatorSquare h V
    let W := charge t F V z L
    let m := evaluationClock a J c d z
    let K := endpoint a J c d z
    (Γ ⊢[PRAAx] le (modes t c d) J) →
    (Γ ⊢[PRAAx] le (accuracyFloor t J d) a) →
    (Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) l) →
    (Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock a J c d)) l) →
    (Γ ⊢[PRAAx] le (precision t (sampleCount a J c d z) J c d) l) →
    (Γ ⊢[PRAAx] le W (rootDenominator h)) → (Γ ⊢[PRAAx] le W (unit h)) →
    (Γ ⊢[PRAAx] le W (unit (cutoff a J c d z))) →
    (Γ ⊢[PRAAx] le W (unit (piClock a J c d z))) → (Γ ⊢[PRAAx] le W (unit m)) →
    (Γ ⊢[PRAAx] comparisons m c d P K l F U V m z (num 13) (unit t)) := by
  intro J c d W m K hm accuracy roots fourier phase root snapshot reference pi value
  unfold comparisons
  ipra_enter [hr] with [hP, hU, time, back, hL, hF, hj, before, tail, early, hm, accuracy, roots,
    fourier, phase, root, snapshot, reference, pi, value] using [J, c, d, W, m, K, subst_cap,
      subst_numeratorSquare, subst_denominatorSquare, subst_modes, subst_accuracyFloor,
      TwistThetaOddMeshSubstitution.subst_phaseClock, subst_phasePrecisionFloor, subst_phaseClock,
      subst_precision, subst_sampleCount, subst_unit, subst_charge, subst_rootDenominator,
      subst_cutoff, subst_piClock, subst_evaluationClock, subst_endpoint]
  ipra_scope r sh Δ shifting [P, U, V, z, t, L, F, h, j, a, l]
  exact (kernel_at l' t' a' P' j' U' V' L' F' h' z' z' r hU time back hP hj hr hL hF before tail early)
    hm accuracy roots fourier phase root snapshot reference pi value

private theorem tail_at (p c d P K S t L r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hS : Γ ⊢[PRAAx] le one S) (height : Γ ⊢[PRAAx] le S K) (hr : Γ ⊢[PRAAx] lt r P)
    (ratio : Γ ⊢[PRAAx] le d ((L*L)*c)) (reserve : Γ ⊢[PRAAx] le (num 16*(L*L)*unit t) S)
    (hour : Γ ⊢[PRAAx] le (two*c*(K*K)) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (period p c d P S r) (period p c d P K r) one (unit t) := by
  let B := monus K S
  have shape : Γ ⊢[PRAAx] K ≐ S+B := eq_add_of_le height
  have read : Γ ⊢[PRAAx] period p c d P K r ≐ period p c d P (S+B) r := by
    ipra_congr (period (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl p, .eqRefl c, .eqRefl d, .eqRefl P, shape, .eqRefl r] using [subst_period]
  have raw := periodization_tail p c d P r S B hP hc hd hS (le_of_lt hr)
    (le_congr (congrMul (.eqRefl _) (congrMul shape shape)) (.eqRefl _) hour)
  have pay : Γ ⊢[PRAAx] le (num 16*d*unit t) (one*(c*S)) := by
    ipra_le 16*𝔞 (unit t)*sl ratio+𝔞 c*sl reserve
  exact distance_symmetric _ _ _ _ (unit_positive t)
    (distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hc hS) (unit_positive t) pay raw))

theorem reduce (p c d P K S l N U V q z t L : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hS : Γ ⊢[PRAAx] le one S) (height : Γ ⊢[PRAAx] le S K)
    (ratio : Γ ⊢[PRAAx] le d ((L*L)*c)) (reserve : Γ ⊢[PRAAx] le (num 16*(L*L)*unit t) S)
    (hour : Γ ⊢[PRAAx] le (two*c*(K*K)) (unit p))
    (full : Γ ⊢[PRAAx] comparisons p c d P K l N U V q z (num 13) (unit t)) :
    Γ ⊢[PRAAx] comparisons p c d P S l N U V q z (num 14) (unit t) := by
  unfold comparisons at full ⊢
  ipra_enter [hr] with [hP, hc, hd, hS, height, ratio, reserve, hour] using [Syn.shift, subst_unit]
  ipra_scope r sh Δ shifting [p, c, d, P, K, S, t, L]
  have near := tail_at p' c' d' P' K' S' t' L' r hP hc hd hS height hr ratio reserve hour
  have high := full.allOpen.wk.impE hr
  simp only [Syn.shift, subst_unit, PTm.subst_num] at high ⊢
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive t') near high)

#print axioms rows
#print axioms reduce

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenCofinalRows

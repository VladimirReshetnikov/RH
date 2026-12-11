import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinPanel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRefinedGridQuadrature
import IPRADerivations.Core.BinderTactics

/-! The entire complex Mellin quadrature on the detector's mesh uses
the original scalar grid bound and a total norm allowance of 32/H. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinGrid

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianEuclideanDistanceName (fraction subst_fraction fraction_order fraction_represents)
open GaussianRationalMetric (bounded comparison_to_cleared)
open GaussianPositiveRealArithmetic (numerator natural_representation)
open GaussianRationalFiniteSum renaming sum → gaussianSum
open GaussianRationalHorner (positive_product)
open GaussianRationalSumMajorant (majorized termsMajorized sum_majorized majorized_congr)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalLE transitive reflexive denominator_positive)
open RationalArithmetic (add)
open RationalNonnegativePowers (fraction_multiply)
open RationalNormalForm (normalize_well_formed)
open RationalSumAdditivity (addedBody added_term sum_additive)
open RationalSumConstants (constantBody sum_constant term_constant)
open RationalSupMetric (denominatorOf)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes)
open TwistThetaDetectorGrid (panelCount subst_panelCount)
open TwistThetaLeftMellinPanel (panelIntegral subst_panelIntegral original_panel_majorized)
open TwistThetaLeftMellinPowerNorm (halfReal subst_halfReal)
open TwistThetaRefinedGridQuadrature (refinedGrid refinedGridBody refined_grid_term)
open TwistThetaRefinedPanelQuadrature (refinementData subst_refinementData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gridData (N prime K T R j p x z H w B : PTm n) : PTm n :=
  pairT (refinementData N prime K T R j p x z H) (pairT w B)

def gridBody (f : PTm 2) : PTm 2 :=
  let d := fstT (var 1)
  let phase := sndT (var 1)
  let candidate := fstT d
  let grid := fstT (sndT d)
  let refinement := sndT (sndT d)
  let clocks := fstT (sndT refinement)
  let input := sndT (sndT refinement)
  let K := fstT grid
  let T := sndT grid
  panelIntegral f (fstT candidate) (sndT candidate) (K+var 0) (T*K)
    (fstT refinement) (fstT clocks) (sndT clocks) (fstT (fstT input)) (sndT (fstT input)) (sndT input)
    T (fstT phase) (sndT phase)

ipra_subst gridData [subst_refinementData]

theorem grid_panel_at (f : PTm 2) (a N prime K T R j p x z H w B : PTm n) :
    Γ ⊢[PRAAx] inst2 (gridBody f) a (gridData N prime K T R j p x z H w B) ≐
      panelIntegral f N prime (K+a) (T*K) R j p x z H T w B := by
  let packet := gridData N prime K T R j p x z H w B
  let phase := sndT packet
  let candidate := fstT (fstT packet)
  let grid := fstT (sndT (fstT packet))
  let refinement := sndT (sndT (fstT packet))
  let clocks := fstT (sndT refinement)
  let input := sndT (sndT refinement)
  have readCutoff : Γ ⊢[PRAAx] fstT candidate ≐ N := by
    ipra_pair_simp using [packet, gridData, refinementData, candidate]
  have readPrime : Γ ⊢[PRAAx] sndT candidate ≐ prime := by
    ipra_pair_simp using [packet, gridData, refinementData, candidate]
  have readMesh : Γ ⊢[PRAAx] fstT grid ≐ K := by
    ipra_pair_simp using [packet, gridData, refinementData, grid]
  have readTimeCutoff : Γ ⊢[PRAAx] sndT grid ≐ T := by
    ipra_pair_simp using [packet, gridData, refinementData, grid]
  have readRefinement : Γ ⊢[PRAAx] fstT refinement ≐ R := by
    ipra_pair_simp using [packet, gridData, refinementData, refinement]
  have readParity : Γ ⊢[PRAAx] fstT clocks ≐ j := by
    ipra_pair_simp using [packet, gridData, refinementData, refinement, clocks]
  have readPrecision : Γ ⊢[PRAAx] sndT clocks ≐ p := by
    ipra_pair_simp using [packet, gridData, refinementData, refinement, clocks]
  have readAmplitude : Γ ⊢[PRAAx] fstT (fstT input) ≐ x := by
    ipra_pair_simp using [packet, gridData, refinementData, refinement, input]
  have readPi : Γ ⊢[PRAAx] sndT (fstT input) ≐ z := by
    ipra_pair_simp using [packet, gridData, refinementData, refinement, input]
  have readRootClock : Γ ⊢[PRAAx] sndT input ≐ H := by
    ipra_pair_simp using [packet, gridData, refinementData, refinement, input]
  have readPhase : Γ ⊢[PRAAx] fstT phase ≐ w := by
    ipra_pair_simp using [packet, gridData, refinementData, phase]
  have readPhaseDenominator : Γ ⊢[PRAAx] sndT phase ≐ B := by
    ipra_pair_simp using [packet, gridData, refinementData, phase]
  simp only [gridBody, inst2, subst_panelIntegral, subst_fstT, subst_sndT, Syn.subst_var,
    PTm.subst_add, PTm.subst_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  change Γ ⊢[PRAAx]
    panelIntegral f (fstT candidate) (sndT candidate) (fstT grid+a) (sndT grid*fstT grid)
      (fstT refinement) (fstT clocks) (sndT clocks) (fstT (fstT input)) (sndT (fstT input)) (sndT input)
      (sndT grid) (fstT phase) (sndT phase) ≐ _
  ipra_congr (panelIntegral f (var 1) (var 2) (var 3+var 0) (var 4*var 3) (var 5) (var 6) (var 7)
    (var 8) (var 9) (var 10) (var 4) (var 11) (var 12) : PTm 13) with
    [.eqRefl a, readCutoff, readPrime, readMesh, readTimeCutoff, readRefinement, readParity, readPrecision, readAmplitude, readPi, readRootClock, readPhase, readPhaseDenominator] using [subst_panelIntegral]

def gridIntegral (f : PTm 2) (N prime K T R j p x z H w B : PTm n) : PTm n :=
  gaussianSum (gridBody f) (panelCount K T) (gridData N prime K T R j p x z H w B)

theorem original_grid_majorized (f : PTm 2) (N prime K T R j p x z H w B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) (hH : Γ ⊢[PRAAx] le one H)
    (hB : Γ ⊢[PRAAx] le one B) (half : Γ ⊢[PRAAx] halfReal w B) :
    Γ ⊢[PRAAx] majorized (gridIntegral f N prime K T R j p x z H w B)
      (add (refinedGrid f N prime K T R j p x z H) (fraction (two*panelCount K T) ((T*K)*H))) := by
  let P := panelCount K T
  let D := (T*K)*H
  let ε := fraction two D
  let d := refinementData N prime K T R j p x z H
  let s := gridData N prime K T R j p x z H w B
  let S := addedBody (refinedGridBody f) constantBody
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hT, hK, hH] using [D]
  have each : Γ ⊢[PRAAx] termsMajorized (gridBody f) S P s (pairT d ε) := by
    unfold termsMajorized
    ipra_enter [_inside] with [hN, hK, hT, hR, hj, coef, hH, hB, half]
      using [P, s, d, ε, D, subst_panelCount, subst_gridData, subst_refinementData, subst_fraction,
        subst_unitAmplitudes, subst_halfReal]
    let sh (q : PTm n) := Syn.shift q
    let d' := refinementData (sh N) (sh prime) (sh K) (sh T) (sh R) (sh j) (sh p) (sh x) (sh z) (sh H)
    let e := fraction two ((sh T*sh K)*sh H)
    have sample := original_panel_majorized f (sh N) (sh prime) (sh K) (sh T) (var 0) (sh R) (sh j) (sh p)
      (sh x) (sh z) (sh H) (sh w) (sh B) hN hK hT hR hj coef hH hB half
    have scalar := (added_term (Γ := lt (var 0) (panelCount (sh K) (sh T)) :: Γ.map Fm.shift) (refinedGridBody f) constantBody (var 0) d' e).eqTrans
      (add_congr (refined_grid_term f (var 0) (sh N) (sh prime) (sh K) (sh T) (sh R) (sh j)
        (sh p) (sh x) (sh z) (sh H)) (by rw [term_constant]; exact .eqRefl e))
    exact majorized_congr (grid_panel_at f (var 0) (sh N) (sh prime) (sh K) (sh T) (sh R) (sh j) (sh p)
      (sh x) (sh z) (sh H) (sh w) (sh B)).eqSymm scalar.eqSymm sample
  have read := (sum_constant P ε (normalize_well_formed _ _ hD)).eqTrans
    ((fraction_multiply two D P one hD (le_refl one)).eqTrans
      (RationalNonnegativePowers.fraction_congr (.eqRefl _) (Common.mul_one_right D)))
  exact majorized_congr (.eqRefl _)
    ((sum_additive (refinedGridBody f) constantBody P d ε).eqTrans (add_congr (.eqRefl _) read))
    (sum_majorized _ _ _ _ _ each)

theorem bounded_from_majorant (z r A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] majorized z r) (cap : Γ ⊢[PRAAx] rationalLE r (fraction A D)) :
    Γ ⊢[PRAAx] bounded z A D := by
  have scaled := comparison_to_cleared _ _ _ _ _ _ (natural_representation r h.andE₁)
    (fraction_represents A D hD) cap
  exact bounded_radius_mono _ _ _ _ _ (denominator_positive r) hD
    (le_congr (mul_comm D (numerator r)) (.eqRefl _) scaled) h.andE₂

/-- A rational bound on the actual refined detector score with 32/H
slack is a norm bound on the original complex grid integral. -/
theorem original_grid_bound (f : PTm 2) (N prime K T R j p x z H w B A D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) (hH : Γ ⊢[PRAAx] le one H)
    (hB : Γ ⊢[PRAAx] le one B) (half : Γ ⊢[PRAAx] halfReal w B) (hD : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] rationalLE (add (refinedGrid f N prime K T R j p x z H) (fraction (num 32) H))
      (fraction A D)) : Γ ⊢[PRAAx] bounded (gridIntegral f N prime K T R j p x z H w B) A D := by
  let P := panelCount K T
  have hDen : Γ ⊢[PRAAx] le one ((T*K)*H) := by ipra_pos with [hT, hK, hH]
  have count : Γ ⊢[PRAAx] le P (num 16*T*K) := mul_le_mul_right K (Common.monus_le_self _ _)
  have pay : Γ ⊢[PRAAx] rationalLE (fraction (two*P) ((T*K)*H)) (fraction (num 32) H) :=
    fraction_order _ _ _ _ hDen hH (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (two*H) count))
  exact bounded_from_majorant _ _ _ _ hD
    (original_grid_majorized f N prime K T R j p x z H w B hN hK hT hR hj coef hH hB half)
    (transitive (add_monotone _ _ _ _ (reflexive _) pay) cap)

#print axioms original_grid_majorized
#print axioms original_grid_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinGrid

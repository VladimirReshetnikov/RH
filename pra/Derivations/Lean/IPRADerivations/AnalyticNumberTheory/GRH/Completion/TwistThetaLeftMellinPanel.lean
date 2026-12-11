import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinFineCells
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Core.BinderTactics

/-! The actual complex fine samples on a detector panel share the
existing scalar quadrature budget, with one explicit panel allowance. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinPanel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianRationalFiniteSum renaming sum → gaussianSum
open GaussianRationalHorner (qmul positive_product subst_qmul)
open GaussianRationalSumMajorant (majorized majorized_congr majorized_multiply fraction_majorized
  sum_majorized termsMajorized)
open RationalAlgebra (add_congr multiply_congr multiply_add)
open RationalArithmetic (add multiply)
open RationalConvexClockRescale (fraction_rescale)
open RationalNonnegativePowers (fraction_multiply fraction_congr)
open RationalNormalForm (normalize_well_formed)
open RationalSumAdditivity (addedBody added_term sum_additive)
open RationalSumConstants (constantBody term_constant sum_constant)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes)
open TwistThetaLeftMellinFineCells (fineCell subst_fineCell fine_cell_majorized)
open TwistThetaLeftMellinPowerNorm (halfReal subst_halfReal)
open TwistThetaRefinedPanelQuadrature (refinementData subst_refinementData fineBody fine_value_at refinedPanel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def panelData (N prime U V R j p x z H T w B : PTm n) : PTm n :=
  pairT (refinementData N prime U V R j p x z H) (pairT T (pairT w B))

def panelBody (f : PTm 2) : PTm 2 :=
  let d := fstT (var 1)
  let phase := sndT (var 1)
  let candidate := fstT d
  let interval := fstT (sndT d)
  let refinement := sndT (sndT d)
  let clocks := fstT (sndT refinement)
  let input := sndT (sndT refinement)
  fineCell f (var 0) (fstT candidate) (sndT candidate) (fstT interval) (sndT interval)
    (fstT refinement) (fstT clocks) (sndT clocks) (fstT (fstT input)) (sndT (fstT input)) (sndT input)
    (fstT phase) (fstT (sndT phase)) (sndT (sndT phase))

ipra_subst panelData [subst_refinementData]

theorem panel_cell_at (f : PTm 2) (i N prime U V R j p x z H T w B : PTm n) :
    Γ ⊢[PRAAx] inst2 (panelBody f) i (panelData N prime U V R j p x z H T w B) ≐
      fineCell f i N prime U V R j p x z H T w B := by
  let packet := panelData N prime U V R j p x z H T w B
  let phase := sndT packet
  let candidate := fstT (fstT packet)
  let interval := fstT (sndT (fstT packet))
  let refinement := sndT (sndT (fstT packet))
  let clocks := fstT (sndT refinement)
  let input := sndT (sndT refinement)
  have readCutoff : Γ ⊢[PRAAx] fstT candidate ≐ N := by
    ipra_pair_simp using [packet, panelData, refinementData, candidate]
  have readPrime : Γ ⊢[PRAAx] sndT candidate ≐ prime := by
    ipra_pair_simp using [packet, panelData, refinementData, candidate]
  have readStart : Γ ⊢[PRAAx] fstT interval ≐ U := by
    ipra_pair_simp using [packet, panelData, refinementData, interval]
  have readDenominator : Γ ⊢[PRAAx] sndT interval ≐ V := by
    ipra_pair_simp using [packet, panelData, refinementData, interval]
  have readRefinement : Γ ⊢[PRAAx] fstT refinement ≐ R := by
    ipra_pair_simp using [packet, panelData, refinementData, refinement]
  have readParity : Γ ⊢[PRAAx] fstT clocks ≐ j := by
    ipra_pair_simp using [packet, panelData, refinementData, refinement, clocks]
  have readPrecision : Γ ⊢[PRAAx] sndT clocks ≐ p := by
    ipra_pair_simp using [packet, panelData, refinementData, refinement, clocks]
  have readAmplitude : Γ ⊢[PRAAx] fstT (fstT input) ≐ x := by
    ipra_pair_simp using [packet, panelData, refinementData, refinement, input]
  have readPi : Γ ⊢[PRAAx] sndT (fstT input) ≐ z := by
    ipra_pair_simp using [packet, panelData, refinementData, refinement, input]
  have readRootClock : Γ ⊢[PRAAx] sndT input ≐ H := by
    ipra_pair_simp using [packet, panelData, refinementData, refinement, input]
  have readTimeCutoff : Γ ⊢[PRAAx] fstT phase ≐ T := by
    ipra_pair_simp using [packet, panelData, refinementData, phase]
  have readPhase : Γ ⊢[PRAAx] fstT (sndT phase) ≐ w := by
    ipra_pair_simp using [packet, panelData, refinementData, phase]
  have readPhaseDenominator : Γ ⊢[PRAAx] sndT (sndT phase) ≐ B := by
    ipra_pair_simp using [packet, panelData, refinementData, phase]
  simp only [panelBody, inst2, subst_fineCell, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change Γ ⊢[PRAAx]
    fineCell f i (fstT candidate) (sndT candidate) (fstT interval) (sndT interval)
      (fstT refinement) (fstT clocks) (sndT clocks) (fstT (fstT input)) (sndT (fstT input)) (sndT input)
      (fstT phase) (fstT (sndT phase)) (sndT (sndT phase)) ≐ _
  ipra_congr (fineCell f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) : PTm 14) with
    [.eqRefl i, readCutoff, readPrime, readStart, readDenominator, readRefinement, readParity, readPrecision, readAmplitude, readPi, readRootClock, readTimeCutoff, readPhase, readPhaseDenominator] using [subst_fineCell]

def panelIntegral (f : PTm 2) (N prime U V R j p x z H T w B : PTm n) : PTm n :=
  qmul (radiusPoint one (V*R)) (gaussianSum (panelBody f) R (panelData N prime U V R j p x z H T w B))

ipra_subst panelIntegral [GaussianDominantPairAlgebra.subst_radiusPoint, GaussianRationalFiniteSum.subst_sum]

private theorem mesh_slack (V R H : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] multiply (fraction one (V*R)) (RationalFiniteSum.sum constantBody R (fraction two H)) ≐
      fraction two (V*H) := by
  have constant := (sum_constant R (fraction two H) (normalize_well_formed _ _ hH)).eqTrans
    (fraction_multiply two H R one hH (le_refl one))
  have combine := (multiply_congr (.eqRefl (fraction one (V*R))) constant).eqTrans
    (fraction_multiply one (V*R) (two*R) (H*one)
      (positive_product _ _ hV hR) (le_congr (.eqRefl _) (Common.mul_one_right H).eqSymm hH))
  exact combine.eqTrans ((fraction_congr (by ipra_ring) (by ipra_ring)).eqTrans
    (fraction_rescale two (V*H) R (positive_product _ _ hV hH) hR))

/-- Scaling and summing the actual complex detector panel preserves the
row majorant and the paid nearest-root rounding term. -/
theorem majorized_of_cells (f : PTm 2) (N prime U V R j p x z H T w B : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (each : Γ ⊢[PRAAx] termsMajorized (panelBody f) (addedBody (fineBody f) constantBody) R
      (panelData N prime U V R j p x z H T w B) (pairT (refinementData N prime U V R j p x z H) (fraction two H))) :
    Γ ⊢[PRAAx] majorized (panelIntegral f N prime U V R j p x z H T w B)
      (add (refinedPanel f N prime U V R j p x z H) (fraction two (V*H))) := by
  let d := refinementData N prime U V R j p x z H
  let ε := fraction two H
  let scale := fraction one (V*R)
  have scaleMajorant := fraction_majorized _ _ _ (positive_product _ _ hV hR)
    (radius_bounded one (V*R) (positive_product _ _ hV hR))
  have total := majorized_multiply _ _ _ _ scaleMajorant (sum_majorized _ _ _ _ _ each)
  have read := (multiply_congr (.eqRefl scale) (sum_additive (fineBody f) constantBody R d ε)).eqTrans
    ((multiply_add scale (RationalFiniteSum.sum (fineBody f) R d) (RationalFiniteSum.sum constantBody R ε)).eqTrans
      (add_congr (.eqRefl _) (mesh_slack V R H hV hR hH)))
  exact majorized_congr (.eqRefl _) read total

/-- Complex norm is bounded by the actual refined panel score plus
2/(T*K*H), independently of the number of subpanels. -/
theorem original_panel_majorized (f : PTm 2) (N prime K T panel R j p x z H w B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (hH : Γ ⊢[PRAAx] le one H) (hB : Γ ⊢[PRAAx] le one B) (half : Γ ⊢[PRAAx] halfReal w B) :
    let U := K+panel
    let V := T*K
    Γ ⊢[PRAAx] majorized (panelIntegral f N prime U V R j p x z H T w B)
      (add (refinedPanel f N prime U V R j p x z H) (fraction two (V*H))) := by
  intro U V
  let d := refinementData N prime U V R j p x z H
  let s := panelData N prime U V R j p x z H T w B
  let ε := fraction two H
  let S := addedBody (fineBody f) constantBody
  have hV : Γ ⊢[PRAAx] le one V := positive_product _ _ hT hK
  have each : Γ ⊢[PRAAx] termsMajorized (panelBody f) S R s (pairT d ε) := by
    unfold termsMajorized
    ipra_enter [hi] with [hN, hK, hT, hR, hj, coef, hH, hB, half]
      using [s, d, ε, U, V, subst_panelData, subst_refinementData, subst_fraction, subst_unitAmplitudes, subst_halfReal]
    let sh (a : PTm n) := Syn.shift a
    let u := sh K+sh panel
    let v := sh T*sh K
    let x' := refinementData (sh N) (sh prime) u v (sh R) (sh j) (sh p) (sh x) (sh z) (sh H)
    let e := fraction two (sh H)
    have sample := fine_cell_majorized f (var 0) (sh N) (sh prime) (sh K) (sh T) (sh panel) (sh R)
      (sh j) (sh p) (sh x) (sh z) (sh H) (sh w) (sh B) hN hK hT hR hi hj coef hH hB half
    have scalar := (added_term (Γ := lt (var 0) (sh R) :: Γ.map Fm.shift) (fineBody f) constantBody (var 0) x' e).eqTrans
      (add_congr (fine_value_at f (var 0) (sh N) (sh prime) u v (sh R) (sh j) (sh p) (sh x) (sh z) (sh H))
        (by rw [term_constant]; exact .eqRefl e))
    exact majorized_congr (panel_cell_at f (var 0) (sh N) (sh prime) u v (sh R)
      (sh j) (sh p) (sh x) (sh z) (sh H) (sh T) (sh w) (sh B)).eqSymm scalar.eqSymm sample
  exact majorized_of_cells f N prime U V R j p x z H T w B hV hR hH each

#print axioms original_panel_majorized

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinPanel

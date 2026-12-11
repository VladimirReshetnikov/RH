import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaWidthRefinedScores

/-! The original unmarked scalar detector row pays the two literal
complex Mellin grids, at the same prime and the same refinements. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinDetector

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianPositiveRealArithmetic (sign numerator natural_representation)
open GaussianRationalHorner (positive_product scalar_congr)
open GaussianRationalMetric (bounded comparison_of_cleared)
open GaussianRationalSumMajorant (majorized_add)
open GaussianRationalSyntheticBounds (add_monotone)
open GeneratedExponentTables (count)
open RationalAlgebra (add_associative add_commutative add_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive denominator_positive reflexive)
open RationalArithmetic (add represents)
open RationalConvexClockRescale (fraction_rescale)
open RationalNonnegativePowers (fraction_congr)
open RationalSupMetric (denominatorOf)
open Riemann.ZeroTest (selectAt_of_eq_succ)
open TwistChoiceSelection (parameters)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaDetectorGrid (panelCount meshFactor mesh_factor_positive)
open TwistThetaDetectorPanelMass (add_fraction_same)
open TwistThetaLeftMellinGrid (gridIntegral original_grid_majorized bounded_from_majorant)
open TwistThetaLeftMellinPowerNorm (halfReal)
open TwistThetaLeftMellinPrecision (rootPrecision root_precision_positive root_precision_pays_grid)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody plain_unit_amplitudes mobius_unit_amplitudes)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaRefinedGridQuadrature (refinedGrid)
open TwistThetaSelectedRefinedScores (pairedLongerRefinementAtTime sum_score_with_common_allowance)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision widthCatalogueRefinement unmarked_longer_catalogue_refinement_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem positive_le_sum (l r : PTm n) (hl : Γ ⊢[PRAAx] sign l) (hr : Γ ⊢[PRAAx] sign r) :
    Γ ⊢[PRAAx] rationalLE l (add l r) := by
  let A := numerator l
  let B := numerator r
  let D := denominatorOf l
  let E := denominatorOf r
  have hD := denominator_positive (Γ := Γ) l
  have hE := denominator_positive (Γ := Γ) r
  have left := natural_representation l hl
  have right := natural_representation r hr
  have rep : Γ ⊢[PRAAx] represents (add l r) (ZT.ofNat (A*E+B*D)) (D*E) := by
    apply scalar_congr (.eqRefl _) ?_ (.eqRefl _) (RationalRepresentations.represents_add _ _ _ _ _ _ left right)
    apply ZT.derive
    simp only [A, B, D, E, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_add, Q.mk_mul, map_add, map_mul]
  exact comparison_of_cleared _ _ _ _ _ _ hD (positive_product D E hD hE) left rep
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right D (le_add_right (A*E) (B*D))))

private theorem clock_slack_le (K T r : PTm n) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] rationalLE (fraction (two*panelCount K T) ((T*K)*rootPrecision r)) (fraction one (num 128)) := by
  let H := rootPrecision r
  have hH := root_precision_positive (Γ := Γ) r
  have den := positive_product (T*K) H (positive_product T K hT hK) hH
  have count : Γ ⊢[PRAAx] le (panelCount K T) (num 16*T*K) := mul_le_mul_right K (Common.monus_le_self _ _)
  exact transitive (fraction_order _ _ _ _ den hH
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (two*H) count))) (root_precision_pays_grid r)

/-- A single paired scalar upper bound controls the two complex norms
and also the norm of their sum. -/
theorem paired_grid_bounds (f g : PTm 2) (N prime K T R j p x z r w B A D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hj : Γ ⊢[PRAAx] le j one)
    (cf : Γ ⊢[PRAAx] unitAmplitudes f N x) (cg : Γ ⊢[PRAAx] unitAmplitudes g N x)
    (hB : Γ ⊢[PRAAx] le one B) (half : Γ ⊢[PRAAx] halfReal w B) (hD : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] rationalLE (add (add (refinedGrid f N prime K T R j p x z (rootPrecision r))
      (refinedGrid g N prime K T R j p x z (rootPrecision r))) (fraction one (num 64))) (fraction A D)) :
    let F := gridIntegral f N prime K T R j p x z (rootPrecision r) w B
    let G := gridIntegral g N prime K T R j p x z (rootPrecision r) w B
    Γ ⊢[PRAAx] bounded F A D ⋏ (bounded G A D ⋏ bounded (GaussianRationalHorner.qadd F G) A D) := by
  intro F G
  let H := rootPrecision r
  let ε := fraction (two*panelCount K T) ((T*K)*H)
  let l := refinedGrid f N prime K T R j p x z H
  let m := refinedGrid g N prime K T R j p x z H
  have hH := root_precision_positive (Γ := Γ) r
  have first := original_grid_majorized f N prime K T R j p x z H w B hN hK hT hR hj cf hH hB half
  have second := original_grid_majorized g N prime K T R j p x z H w B hN hK hT hR hj cg hH hB half
  have small := clock_slack_le K T r hK hT
  have doubled : Γ ⊢[PRAAx] add (fraction one (num 128)) (fraction one (num 128)) ≐ fraction one (num 64) :=
    (add_fraction_same (Γ := Γ) one one (num 128) (by ipra_pos)).eqTrans
      ((fraction_congr (by ipra_ring) (by ipra_ring)).eqTrans
        (fraction_rescale one (num 64) two (by ipra_pos) (by ipra_pos)))
  have slack := rationalLE_congr (.eqRefl _) doubled (add_monotone _ _ _ _ small small)
  have together := transitive (rationalLE_congr (sum_score_with_common_allowance l m ε).eqSymm (.eqRefl _)
    (add_monotone _ _ _ _ (reflexive (add l m)) slack)) cap
  have left := positive_le_sum _ _ first.andE₁ second.andE₁
  have right := rationalLE_congr (.eqRefl _) (add_commutative _ _)
    (positive_le_sum _ _ second.andE₁ first.andE₁)
  exact .andI (bounded_from_majorant _ _ _ _ hD first (transitive left together))
    (.andI (bounded_from_majorant _ _ _ _ hD second (transitive right together))
      (bounded_from_majorant _ _ _ _ hD (majorized_add F G _ _ first second) together))

def detectorNumerator (q W : PTm n) : PTm n := num 32*((q*W)*(q*W))+two

private theorem detector_radius (q W : PTm n) : Γ ⊢[PRAAx]
    add (add (fraction ((q*W)*(q*W)) two) (fraction one (num 64))) (fraction one (num 64)) ≐
      fraction (detectorNumerator q W) (num 64) := by
  let X := (q*W)*(q*W)
  have h32 : Γ ⊢[PRAAx] le one (num 32) := by ipra_pos
  have h64 : Γ ⊢[PRAAx] le one (num 64) := by ipra_pos
  have base : Γ ⊢[PRAAx] fraction X two ≐ fraction (num 32*X) (num 64) :=
    ((fraction_congr (mul_comm (num 32) X) (by ipra_ring)).eqTrans
      (fraction_rescale X two (num 32) Common.one_le_two h32)).eqSymm
  have eps : Γ ⊢[PRAAx] add (fraction one (num 64)) (fraction one (num 64)) ≐ fraction two (num 64) :=
    (add_fraction_same one one (num 64) h64).eqTrans (fraction_congr (by ipra_ring) (.eqRefl _))
  exact (add_associative _ _ _).eqTrans ((add_congr base eps).eqTrans
    (add_fraction_same (num 32*X) two (num 64) h64))

/-- At an unmarked ordinary candidate both literal complex theta grids
on the left edge satisfy the one scheduled detector radius. -/
theorem ordinary_unmarked_grid_bounds (i q a k W s p₀ p z L R r w B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W)
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) k))
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B) (half : Γ ⊢[PRAAx] halfReal w B)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k W) p₀) (clock : Γ ⊢[PRAAx] le (widthPrecision q k W) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ i) (parameters q a (selectorData q k W s p₀ z)) ≐ zero) :
    let T := pw (q*W) k
    let N := coefficientCutoff T
    let K := meshFactor T N
    let F := gridIntegral plainBody (N+L) i K T R one p zero z (rootPrecision r) w B
    let G := gridIntegral mobiusBody (N+L) i K T R one p zero z (rootPrecision r) w B
    let A := detectorNumerator q W
    Γ ⊢[PRAAx] bounded F A (num 64) ⋏ (bounded G A (num 64) ⋏
      bounded (GaussianRationalHorner.qadd F G) A (num 64)) := by
  intro T N K F G A
  let H := rootPrecision r
  have hT : Γ ⊢[PRAAx] le one T := le_trans (by ipra_le!) large
  have hN : Γ ⊢[PRAAx] le one (N+L) := by ipra_pos with [hT] using [N, coefficientCutoff]
  have hK := mesh_factor_positive T N hT
  have selected := unmarked_longer_catalogue_refinement_le i (count q) q a k W s p₀ p z L R H hq hW large
    (le_refl (succ (count q))) hR (root_precision_positive r) clock₀ clock off
  have read : Γ ⊢[PRAAx] widthCatalogueRefinement i (count q) q k W s L R p z H ≐
      pairedLongerRefinementAtTime plainBody mobiusBody i T L R one p zero z H :=
    selectAt_of_eq_succ _ _ (eqb_of_eq (.eqRefl _))
  have score := rationalLE_congr read (.eqRefl _) selected
  have paid := rationalLE_congr (.eqRefl _) (detector_radius q W)
    (add_monotone _ _ _ _ score (reflexive (fraction one (num 64))))
  exact paired_grid_bounds plainBody mobiusBody (N+L) i K T R one p zero z r w B A (num 64)
    hN hK hT hR (le_refl one) (plain_unit_amplitudes (N+L) zero) (mobius_unit_amplitudes (N+L) zero)
    hB half (by ipra_pos) paid

#print axioms paired_grid_bounds
#print axioms ordinary_unmarked_grid_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinDetector

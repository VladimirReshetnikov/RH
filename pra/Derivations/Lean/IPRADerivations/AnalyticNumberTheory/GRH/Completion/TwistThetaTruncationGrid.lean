import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTruncationAtNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorQuadrature
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Core.SpecializeTactic

/-! Explicit coefficient and square-root cutoffs for the detector's
literal harmonic-weighted grid. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaTruncationGrid

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_represents fraction_order subst_fraction)
open GaussianRationalL1 (nonnegative_of_representation)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (add_congr add_commutative add_associative multiply_add multiply_commutative)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add multiply subst_multiply multiply_monotone)
open RationalConvexClockRescale (fraction_rescale)
open RationalFiniteSum (sum termwiseLE sum_monotone)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open RationalNormalForm (normalize_well_formed)
open RationalSquareRootBounds (square)
open RationalSumAdditivity (addedBody added_term sum_additive)
open RationalSumConstants (constantBody term_constant sum_constant)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaDetectorGrid (gridEnd panelCount panel_node_inside subst_panelCount)
open TwistThetaDetectorPanelMass (add_fraction_same)
open TwistThetaDetectorQuadrature (detectorFold)
open TwistThetaDetectorShellSum (weightedPanelBody weighted_panel_at)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaTruncationAtNode (nodeError lowerSample original_node_truncation)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficientCutoff (T : PTm n) : PTm n := num 16384*T*T*T
def rootScale (T : PTm n) : PTm n := num 4096*T
def pointAllowance (T : PTm n) : PTm n := fraction one (num 1024*T)

ipra_subst pointAllowance

private theorem one_series_payment (T : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] nodeError T (coefficientCutoff T) (rootScale T) ≐ fraction one (num 2048*T) := by
  let den := rootScale T
  let factor := num 4*(T*T)
  have denPos : Γ ⊢[PRAAx] le one den := by ipra_pos with [hT] using [den, rootScale]
  have factorPos : Γ ⊢[PRAAx] le one factor := by ipra_pos with [hT] using [factor]
  have read : Γ ⊢[PRAAx] fraction (one*factor) (den*factor) ≐ fraction factor (coefficientCutoff T) :=
    fraction_congr (one_mul factor) (by dsimp only [den, factor, rootScale, coefficientCutoff]; ipra_ring)
  have start := fraction_rescale one den factor denPos factorPos
  have double := add_fraction_same one one den denPos
  have halfPos : Γ ⊢[PRAAx] le one (num 2048*T) := by ipra_pos with [hT]
  have step : Γ ⊢[PRAAx] fraction (one+one) den ≐ fraction (one*two) ((num 2048*T)*two) :=
    fraction_congr (by ipra_ring) (by dsimp only [den, rootScale]; ipra_ring)
  exact (add_congr (read.eqSymm.eqTrans start) (.eqRefl _)).eqTrans
    (double.eqTrans (step.eqTrans (fraction_rescale one (num 2048*T) two halfPos Common.one_le_two)))

/-- The two literal sampled series at an original grid node cost a
total one-sided error of at most `1/(1024*T)`. -/
theorem two_series_at_node (f g : PTm 2) (T K panel prime L j p x y z r s : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hK : Γ ⊢[PRAAx] le one K)
    (inGrid : Γ ⊢[PRAAx] lt panel (panelCount K T)) (hj : Γ ⊢[PRAAx] le j one)
    (fRows : Γ ⊢[PRAAx] unitAmplitudes f (coefficientCutoff T+L) x)
    (gRows : Γ ⊢[PRAAx] unitAmplitudes g (coefficientCutoff T+L) y)
    (fWitness : Γ ⊢[PRAAx] rationalLE (square r)
      (weightedNorm (thetaSum f (coefficientCutoff T+L) (succ prime) (K+panel) (T*K) j p x z) (K+panel) (T*K)))
    (gWitness : Γ ⊢[PRAAx] rationalLE (square s)
      (weightedNorm (thetaSum g (coefficientCutoff T+L) (succ prime) (K+panel) (T*K) j p y z) (K+panel) (T*K))) :
    let l := lowerSample f (coefficientCutoff T) prime (K+panel) (T*K) j p x z (rootScale T)
    let m := lowerSample g (coefficientCutoff T) prime (K+panel) (T*K) j p y z (rootScale T)
    Γ ⊢[PRAAx] rationalLE (add r s) (add (add l m) (pointAllowance T)) := by
  intro l m
  let U := K+panel
  let V := T*K
  let N := coefficientCutoff T
  let H := rootScale T
  let e := nodeError T N H
  have hN : Γ ⊢[PRAAx] le one N := by ipra_pos with [hT] using [N, coefficientCutoff]
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos with [hT] using [H, rootScale]
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hK, hT] using [V]
  have floor : Γ ⊢[PRAAx] le V (T*U) := mul_le_mul_left T (le_add_right K panel)
  have ceiling : Γ ⊢[PRAAx] le U (num 16*V) :=
    le_congr (.eqRefl _) (by dsimp only [gridEnd, V]; ipra_ring)
      (le_of_lt (panel_node_inside K T panel hT inGrid))
  have left := original_node_truncation f N L prime U V T j p x z H r hN hV hH floor ceiling hj fRows fWitness
  have right := original_node_truncation g N L prime U V T j p y z H s hN hV hH floor ceiling hj gRows gWitness
  have halfPos : Γ ⊢[PRAAx] le one (num 2048*T) := by ipra_pos with [hT]
  have quarterPos : Γ ⊢[PRAAx] le one (num 1024*T) := by ipra_pos with [hT]
  have collapse := one_series_payment T hT
  have double := (add_congr collapse collapse).eqTrans (add_fraction_same one one (num 2048*T) halfPos)
  have scaleRead : Γ ⊢[PRAAx] fraction (one+one) (num 2048*T) ≐
      fraction (one*two) ((num 1024*T)*two) := fraction_congr (by ipra_ring) (by ipra_ring)
  have scale := scaleRead.eqTrans
    (fraction_rescale one (num 1024*T) two quarterPos Common.one_le_two)
  have regroup : Γ ⊢[PRAAx] add (add l e) (add m e) ≐ add (add l m) (add e e) :=
    (add_associative l e (add m e)).eqTrans
      ((add_congr (.eqRefl _) ((add_associative e m e).eqSymm.eqTrans
        ((add_congr (add_commutative e m) (.eqRefl _)).eqTrans (add_associative m e e)))).eqTrans
      (add_associative l m (add e e)).eqSymm)
  exact rationalLE_congr (.eqRefl _) (regroup.eqTrans (add_congr (.eqRefl _) (double.eqTrans scale)))
    (add_monotone _ _ _ _ left right)

def rowsPaid (f g : PTm 2) (K T x y : PTm n) : Fm PTm n := .all
  (lt (var 0) (panelCount (Syn.shift K) (Syn.shift T)) ⟶ rationalLE
    (inst2 f (var 0) (Syn.shift x)) (add (inst2 g (var 0) (Syn.shift y)) (pointAllowance (Syn.shift T))))

ipra_subst rowsPaid [Syn.subst_shift, Syn.shift_subst]

private theorem weighted_allowance (K T i : PTm n) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] rationalLE (multiply (fraction one (K+i)) (pointAllowance T)) (fraction one (num 1024*T*K)) := by
  have hi : Γ ⊢[PRAAx] le one (K+i) := by ipra_pos with [hK]
  have hD : Γ ⊢[PRAAx] le one (num 1024*T) := by ipra_pos with [hT]
  have hL : Γ ⊢[PRAAx] le one ((K+i)*(num 1024*T)) := by ipra_pos with [hi,hD]
  have hR : Γ ⊢[PRAAx] le one (num 1024*T*K) := by ipra_pos with [hD,hK]
  have read : Γ ⊢[PRAAx] multiply (fraction one (K+i)) (pointAllowance T) ≐
      fraction one ((K+i)*(num 1024*T)) :=
    (fraction_multiply one (K+i) one (num 1024*T) hi hD).eqTrans
      (fraction_congr (one_mul one) (.eqRefl _))
  exact rationalLE_congr read.eqSymm (.eqRefl _)
    (fraction_order _ _ _ _ hL hR (by ipra_le!))

/-- The harmonic-weighted sum on the whole checked grid pays at most
`1/64` for both omitted coefficient tails and both root roundings. -/
theorem integrated_truncation_budget (f g : PTm 2) (K T x y : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) (rows : Γ ⊢[PRAAx] rowsPaid f g K T x y) :
    Γ ⊢[PRAAx] rationalLE (detectorFold f K T x) (add (detectorFold g K T y) (fraction one (num 64))) := by
  let P := panelCount K T
  let D := num 1024*T*K
  let c := fraction one D
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hT,hK] using [D]
  have each : Γ ⊢[PRAAx] termwiseLE (weightedPanelBody f) (addedBody (weightedPanelBody g) constantBody) P
      (pairT K x) (pairT (pairT K y) c) := by
    unfold termwiseLE
    ipra_enter [hi] with [hK, hT, rows] using [subst_rowsPaid, c, D, P, subst_fraction]
    let K' := Syn.shift K
    let T' := Syn.shift T
    let x' := Syn.shift x
    let y' := Syn.shift y
    let i : PTm (n+1) := var 0
    let weight := fraction one (K'+i)
    let c' := fraction one (num 1024*T'*K')
    ipra_specialize rows at i as row with [hi] using [subst_inst2]
    let Δ := lt i (panelCount K' T') :: Γ.map Fm.shift
    have den : Δ ⊢[PRAAx] le one (K'+i) := le_trans hK (le_add_right K' i)
    have positive := nonnegative_of_representation weight one (K'+i) den (fraction_represents one _ den)
    have paid := multiply_monotone weight _ _ positive row
    have old := weighted_panel_at (Γ := Δ) f K' i x'
    have new := weighted_panel_at (Γ := Δ) g K' i y'
    have cap := weighted_allowance K' T' i hK hT
    have split := multiply_add (Γ := Δ) weight (inst2 g i y') (pointAllowance T')
    have rhs := (added_term (weightedPanelBody g) constantBody i (pairT K' y') c').eqTrans
      (add_congr new (by rw [term_constant]; exact .eqRefl _))
    exact rationalLE_congr old.eqSymm rhs.eqSymm
      (transitive (rationalLE_congr (.eqRefl _) split paid) (add_monotone _ _ _ _ (reflexive _) cap))
  have sumBound := sum_monotone _ _ _ _ _ each
  have normal := sum_constant P c (normalize_well_formed _ _ hD)
  have count : Γ ⊢[PRAAx] le P (num 16*T*K) := mul_le_mul_right K (Common.monus_le_self _ _)
  have cleared : Γ ⊢[PRAAx] le (num 64*P) (one*D) :=
    le_congr (.eqRefl _) (by dsimp only [D]; ipra_ring) (mul_le_mul_left (num 64) count)
  have error := rationalLE_congr ((normal.eqTrans (fraction_multiply one D P one hD (le_refl one))).eqTrans
    (fraction_congr (one_mul P) (Common.mul_one_right D))).eqSymm (.eqRefl _)
    (fraction_order _ _ _ _ hD (by ipra_pos) cleared)
  exact transitive (rationalLE_congr (.eqRefl _) (sum_additive _ _ P _ c) sumBound)
    (add_monotone _ _ _ _ (reflexive _) error)

#print axioms two_series_at_node
#print axioms integrated_truncation_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaTruncationGrid

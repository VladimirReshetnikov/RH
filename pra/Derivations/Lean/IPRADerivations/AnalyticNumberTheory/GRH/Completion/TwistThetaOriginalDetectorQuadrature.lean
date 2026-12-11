import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorQuadrature
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalFirstMomentAtNode

/-! The full quadrature estimate for the literal sampled marked-prime
scores, after exchanging the panel and candidate sums. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalDetectorQuadrature

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianCoefficientNameBounds (unit unit_positive)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr rationalEq_congr transitive)
open RationalArithmetic (add)
open GaussianRationalSyntheticBounds (add_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RationalNonnegativePowers (fraction_congr)
open RationalConvexClockRescale (fraction_rescale)
open TwistThetaDetectorPanelMass (add_fraction_same)
open RationalFiniteSum (sum sum_ext)
open RationalFiniteFubini (rowFirst columnFirst columnSumBody column_sum_at)
open TwistChoiceSelection (parameters)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaDetectorFubini (markedEntries weightedEntries interchange)
open TwistThetaDetectorGrid (panelCount shellCount)
open TwistThetaDetectorSamples (gridData samplePanels harmonicWeight sampled_first_moment weighted_sample_column)
open TwistThetaDetectorShellPanels (offset shellPanels panel_address)
open TwistThetaDetectorShellSum (weightedPanelBody weighted_panel_at rowBounds)
open TwistThetaDetectorQuadrature (detectorFold shellRowBounds detector_fold_le)
open TwistThetaDetectorQuadratureBudget (localCoefficient)
open TwistThetaQuadratureFirstMoment (firstCost)
open TwistThetaOriginalFirstMomentAtNode (sampled_first_moment_at_node)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

abbrev momentRows (detector f : PTm 2) : PTm 2 := columnSumBody (markedEntries detector (samplePanels f))

private theorem sampled_shell_rows (f detector : PTm 2)
    (N d K k g W j p x z pᵣ q a y H : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hW : Γ ⊢[PRAAx] le one W)
    (hk : Γ ⊢[PRAAx] le two k) (hj : Γ ⊢[PRAAx] le j one) (hH : Γ ⊢[PRAAx] le one H)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    let T := pw W k
    let C := firstCost k*(T*T)
    let z₀ := pairT (T*T) (pairT (parameters q a y) (gridData N K T j p x z H))
    Γ ⊢[PRAAx] rowBounds (momentRows detector f) K T k g z₀
      (fraction (localCoefficient C W (unit d) g) (pw two g*unit d)) := by
  intro T C z₀
  ipra_enter [hi] with [hN, hK, hW, hk, hj, hH, coef] using [T, C, z₀]
  let K' := Syn.shift K
  let W' := Syn.shift W
  let k' := Syn.shift k
  let g' := Syn.shift g
  let T' := pw W' k'
  let N' := Syn.shift N
  let j' := Syn.shift j
  let p' := Syn.shift p
  let x' := Syn.shift x
  let z' := Syn.shift z
  let H' := Syn.shift H
  let y' := parameters (Syn.shift q) (Syn.shift a) (Syn.shift y)
  let data := gridData N' K' T' j' p' x' z' H'
  let t := offset K' T' k' g'+var 0
  let Δ := lt (var 0) (shellPanels K' T' k' g') :: Γ.map Fm.shift
  have inside := (panel_address K' T' k' g' (var 0) (pw_one_le hW k') hi).andE₂
  have atNode := sampled_first_moment_at_node f detector N' (Syn.shift d) K' k' g' W' t j' p' x' z'
    (Syn.shift pᵣ) (Syn.shift q) (Syn.shift a) (Syn.shift y) H' hN hK hW hk hj hH inside coef
  have read := (column_sum_at (Γ := Δ) (markedEntries detector (samplePanels f)) t (T'*T') (pairT y' data)).eqTrans
    (sampled_first_moment detector f (T'*T') t y' N' K' T' j' p' x' z' H')
  exact rationalLE_congr read.eqSymm (.eqRefl _) atNode

private theorem sampled_rows (f detector : PTm 2) (N d K k W j p x z pᵣ q a y H : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hW : Γ ⊢[PRAAx] le one W)
    (hk : Γ ⊢[PRAAx] le two k) (hj : Γ ⊢[PRAAx] le j one) (hH : Γ ⊢[PRAAx] le one H)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    let T := pw W k
    let C := firstCost k*(T*T)
    let z₀ := pairT (T*T) (pairT (parameters q a y) (gridData N K T j p x z H))
    Γ ⊢[PRAAx] shellRowBounds (momentRows detector f) K T k W (unit d) C z₀ (shellCount W) := by
  intro T C z₀
  ipra_enter [_hg] with [hN, hK, hW, hk, hj, hH, coef] using [T, C, z₀]
  exact sampled_shell_rows f detector (Syn.shift N) (Syn.shift d) (Syn.shift K) (Syn.shift k) (var 0)
    (Syn.shift W) (Syn.shift j) (Syn.shift p) (Syn.shift x) (Syn.shift z) (Syn.shift pᵣ)
    (Syn.shift q) (Syn.shift a) (Syn.shift y) (Syn.shift H) hN hK hW hk hj hH coef

theorem score_total_read (f detector : PTm 2) (N K T j p x z y H X : PTm n) :
    let P := panelCount K T
    let d := gridData N K T j p x z H
    let matrix := markedEntries detector (weightedEntries (samplePanels f) harmonicWeight)
    Γ ⊢[PRAAx] rowFirst matrix X P (pairT y d) ≐
      detectorFold (momentRows detector f) K T (pairT X (pairT y d)) := by
  intro P d matrix
  refine (interchange detector harmonicWeight (samplePanels f) X P y d).eqTrans ?_
  apply sum_ext
  ipra_enter [_hi] using [d, P]
  let i : PTm (n+1) := var 0
  let K' := Syn.shift K
  let T' := Syn.shift T
  let N' := Syn.shift N
  let j' := Syn.shift j
  let p' := Syn.shift p
  let x' := Syn.shift x
  let z' := Syn.shift z
  let y' := Syn.shift y
  let H' := Syn.shift H
  let X' := Syn.shift X
  let d' := gridData N' K' T' j' p' x' z' H'
  let Δ := lt i (panelCount K' T') :: Γ.map Fm.shift
  have source := (column_sum_at (Γ := Δ) matrix i X' (pairT y' d')).eqTrans
    (weighted_sample_column detector f X' i y' N' K' T' j' p' x' z' H')
  have unweighted := (column_sum_at (Γ := Δ) (markedEntries detector (samplePanels f)) i X' (pairT y' d')).eqTrans
    (sampled_first_moment detector f X' i y' N' K' T' j' p' x' z' H')
  have target := (weighted_panel_at (momentRows detector f) K' i (pairT X' (pairT y' d'))).eqTrans
    (multiply_congr (.eqRefl _) unweighted)
  exact rationalEq_congr source.eqSymm target.eqSymm (.eqRefl _)

/-- Bound the actual sum of marked finite theta scores with its entire
observation allowance, in the candidate-first order used by the detector. -/
theorem marked_score_total_le (f detector : PTm 2) (N d K k W j p x z pᵣ q a y H : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hW : Γ ⊢[PRAAx] le one W)
    (hk : Γ ⊢[PRAAx] le two k) (hj : Γ ⊢[PRAAx] le j one) (hH : Γ ⊢[PRAAx] le one H)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    let T := pw W k
    let X := T*T
    let C := firstCost k*X
    let Y := parameters q a y
    let data := gridData N K T j p x z H
    let matrix := markedEntries detector (weightedEntries (samplePanels f) harmonicWeight)
    Γ ⊢[PRAAx] rationalLE (rowFirst matrix X (panelCount K T) (pairT Y data))
      (fraction (C*(two*k*W*unit d+num 3*shellCount W*k)) (unit d)) := by
  intro T X C Y data matrix
  have rows := sampled_rows f detector N d K k W j p x z pᵣ q a y H hN hK hW hk hj hH coef
  have bound := detector_fold_le (momentRows detector f) K k W (unit d) C (pairT X (pairT Y data))
    hK (le_trans Common.one_le_two hk) hW (unit_positive d) rows
  exact rationalLE_congr (score_total_read f detector N K T j p x z Y H X).eqSymm (.eqRefl _) bound

/-- The exact rational candidate-first score fold before any thresholding. -/
abbrev scoreTotal (f detector : PTm 2) (N K T j p x z y H : PTm n) : PTm n :=
  rowFirst (markedEntries detector (weightedEntries (samplePanels f) harmonicWeight))
    (T*T) (panelCount K T) (pairT y (gridData N K T j p x z H))

/-- Choose the time observation clock so its total allowance across the
dyadic shells is at most a quarter of the leading scale. -/
def observationClock (W : PTm n) : PTm n := binaryLength (num 12*shellCount W)

ipra_subst observationClock

theorem marked_score_total_paid (f detector : PTm 2) (N K k W j p x z pᵣ q a y H : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hW : Γ ⊢[PRAAx] le one W)
    (hk : Γ ⊢[PRAAx] le two k) (hj : Γ ⊢[PRAAx] le j one) (hH : Γ ⊢[PRAAx] le one H)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    let T := pw W k
    let C := firstCost k*(T*T)
    Γ ⊢[PRAAx] rationalLE (scoreTotal f detector N K T j p x z (parameters q a y) H)
      (fraction (num 9*C*k*W) (num 4)) := by
  intro T C
  let d := observationClock W
  let D := unit d
  let G := shellCount W
  have clock : Γ ⊢[PRAAx] le (num 12*G) D := (binary_length_correct (num 12*G)).andE₁
  have multiple : Γ ⊢[PRAAx] le (num 12*G) (W*D) :=
    le_trans clock (le_congr (one_mul D) (.eqRefl _) (mul_le_mul_right D hW))
  have charge : Γ ⊢[PRAAx] rationalLE (fraction (C*(two*k*W*D+num 3*G*k)) D)
      (fraction (num 9*C*k*W) (num 4)) := by
    apply fraction_order _ _ _ _ (unit_positive d) (by ipra_pos)
    ipra_le 𝔞 C*𝔞 k*sl multiple
  exact transitive (marked_score_total_le f detector N d K k W j p x z pᵣ q a y H hN hK hW hk hj hH coef) charge

/-- The two coefficient sequences together meet the explicit quadratic
detector's score budget. -/
theorem two_score_totals_paid (f g detector : PTm 2) (N K k W j p x x' z pᵣ q a y H : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hW : Γ ⊢[PRAAx] le one W)
    (hk : Γ ⊢[PRAAx] le two k) (hj : Γ ⊢[PRAAx] le j one) (hH : Γ ⊢[PRAAx] le one H)
    (left : Γ ⊢[PRAAx] unitAmplitudes f N x) (right : Γ ⊢[PRAAx] unitAmplitudes g N x') :
    let T := pw W k
    Γ ⊢[PRAAx] rationalLE (add (scoreTotal f detector N K T j p x z (parameters q a y) H)
      (scoreTotal g detector N K T j p x' z (parameters q a y) H))
      (fraction (num 36*k*pw (succ (two*k)) two*(T*T)*W) one) := by
  intro T
  let C := firstCost k*(T*T)
  let R := num 9*C*k*W
  let L := num 36*k*pw (succ (two*k)) two*(T*T)*W
  have lhs := marked_score_total_paid f detector N K k W j p x z pᵣ q a y H hN hK hW hk hj hH left
  have rhs := marked_score_total_paid g detector N K k W j p x' z pᵣ q a y H hN hK hW hk hj hH right
  have pay : Γ ⊢[PRAAx] R+R ≐ L*num 4 := by
    unfold R C L firstCost
    ipra_ring
  have same : Γ ⊢[PRAAx] fraction (R+R) (num 4) ≐ fraction L one :=
    (fraction_congr pay (one_mul (num 4)).eqSymm).eqTrans
      (fraction_rescale L one (num 4) (le_refl one) (by ipra_pos))
  have total := (add_fraction_same R R (num 4) (by ipra_pos)).eqTrans same
  exact rationalLE_congr (.eqRefl _) total (add_monotone _ _ _ _ lhs rhs)

#print axioms score_total_read
#print axioms marked_score_total_le
#print axioms two_score_totals_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalDetectorQuadrature

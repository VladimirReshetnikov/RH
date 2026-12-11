import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaExponentialRateStep
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricPowerSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalSuffixFactors
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialProduct
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! The actual rational mesh base is strictly between zero and one.
Its literal numerator and denominator can feed the variable-weight
prime hinge at every finite derivative node. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaRationalMeshBase

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianDominantPairAlgebra
  (radiusPoint radiusNumerator radius_congr radius_multiply radius_numerator_norm radius_power radius_represents)
open GaussianPositiveExponentialProduct (positive_scalar_sum)
open GaussianPositiveExponentialTermBound (actual_positive_fraction original_monomial_lower)
open GaussianPositiveRealArithmetic (natural_representation)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical positive_product qmul represents_congr)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalLowerBounds (lower lower_to_cleared lower_congr reciprocal_identity_of_lower)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalReciprocal (power powerF qone reciprocal_canonical)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReciprocalHorner (qmul_one_right)
open PrimeRemainderRationalSuffixFactors (combined_gap gap_covers_common_mass negative_suffix_factor_distance)
open RationalGaussianEmbedding (axis_roundtrip embed_from_representation)
open RationalSupMetric (denominatorOf)
open SignedGammaExponentialRateStep (input multiplier)
open SignedGammaGeometricPowerSeries
  (geometricNumerator nodeBase nodeScale powerSeries signed_node_as_power_series signed_series_at_ratio)
open SignedGammaGeometricWeights (geometricGrid)
open SignedGammaLiteralMomentReadback (amplitudeBody)
open SignedGammaSignedSampleJet (signedSamples)
open SignedGammaWindowSelection (Grid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact numerator of the reciprocal of the finite exponential is
the denominator of the computed positive real scalar sum. -/
def multiplierNumerator (A F Q K : PTm n) : PTm n :=
  denominatorOf (fstT (scalarSum (input A F Q) K))

def multiplierDenominator (A F Q K : PTm n) : PTm n :=
  GaussianPositiveRealArithmetic.numerator (fstT (scalarSum (input A F Q) K))

theorem multiplier_ratio (A F Q K : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hQ : Γ ⊢[PRAAx] le one Q) :
    let P := multiplierNumerator A F Q K
    let D := multiplierDenominator A F Q K
    Γ ⊢[PRAAx] le one P ⋏ le P D ⋏ multiplier A F Q K ≐ radiusPoint P D := by
  intro P D
  let x := input A F Q
  let y := scalarSum x K
  let u := multiplier A F Q K
  let v := radiusPoint P D
  have hP : Γ ⊢[PRAAx] le one P := RationalArgmin.denominator_positive _
  have hFQ : Γ ⊢[PRAAx] le one (F*Q) := positive_product F Q hF hQ
  have hy := positive_scalar_sum x K (actual_positive_fraction A (F*Q) hFQ)
  have canonical := GaussianRationalFiniteSum.sum_canonical (Γ := Γ) scalarBody (succ K) x
  have read := (GaussianTranslatedNonconstant.recode_eq y canonical).eqSymm.eqTrans (axis_roundtrip y hy.andE₁)
  have rep : Γ ⊢[PRAAx] GaussianRationalHorner.represents y (radiusNumerator D) P :=
    represents_congr read.eqSymm (GaussianRootAlgebra.equal_refl _) (.eqRefl _)
      (embed_from_representation _ _ _ (natural_representation (fstT y) hy.andE₂))
  have floor : Γ ⊢[PRAAx] lower y one one :=
    lower_congr (.eqRefl _) (pw_zero A) ((congrMul (fact_zero zero) (pw_zero (F*Q))).eqTrans (one_mul one))
      (original_monomial_lower A (F*Q) zero K hFQ (zero_le K))
  have clear := lower_to_cleared y (radiusNumerator D) P one one hP (le_refl one) rep floor
  have order : Γ ⊢[PRAAx] le P D := nat_sqrt_mono (by ipra_le! with [clear, radius_numerator_norm D])
  have hD := le_trans hP order
  have shape : Γ ⊢[PRAAx] y ≐ radiusPoint D P :=
    canonical_unique _ _ _ P canonical (ofGaussian_canonical _ _ hP) hP rep (radius_represents D P hP)
  have inverse : Γ ⊢[PRAAx] qmul y u ≐ qone :=
    reciprocal_identity_of_lower y one one (le_refl one) (le_refl one) floor
  have switched : Γ ⊢[PRAAx] qmul v y ≐ qone :=
    (qmul_congr (.eqRefl v) shape).eqTrans (inverse_radius D P hD hP)
  have ratio : Γ ⊢[PRAAx] u ≐ v :=
    (qmul_one_right u (reciprocal_canonical y)).eqSymm.eqTrans
      ((qmul_congr (.eqRefl u) ((qmul_commutative y v).eqTrans switched).eqSymm).eqTrans
        (qmul_roundtrip u y v ((qmul_commutative u y).eqTrans inverse) (ofGaussian_canonical _ _ hD)))
  exact .andI hP (.andI order ratio)

def nodeNumerator (B A F Q K i : PTm n) : PTm n := B*pw (multiplierNumerator A F Q K) i

def nodeDenominator (B A F Q K i : PTm n) : PTm n := succ B*pw (multiplierDenominator A F Q K) i

/-- The literal product of the coarse center ratio and the finite
rate multiplier to power i has an exact positive, proper fraction. -/
theorem node_ratio (B A F Q K i : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hF : Γ ⊢[PRAAx] le one F) (hQ : Γ ⊢[PRAAx] le one Q) :
    let U := nodeNumerator B A F Q K i
    let V := nodeDenominator B A F Q K i
    Γ ⊢[PRAAx] le one U ⋏ lt U V ⋏
      qmul (radiusPoint B (succ B)) (power (multiplier A F Q K) i) ≐ radiusPoint U V := by
  intro U V
  let P := multiplierNumerator A F Q K
  let D := multiplierDenominator A F Q K
  ipra_rcases multiplier_ratio A F Q K hF hQ as ⟨hP, hPD, hmult⟩
  have hD : Γ ⊢[PRAAx] le one D := by ipra_le! with [hP, hPD]
  have pos : Γ ⊢[PRAAx] le one (pw P i) := by ipra_pos with [hP]
  have strict : Γ ⊢[PRAAx] lt U V := lt_of_lt_of_le
    (Order.mul_lt_mul_right pos (le_refl (succ B)))
    (mul_le_mul_left (succ B) (pw_le_pw i hPD))
  have read := (congrAp2 powerF (.eqRefl i) hmult).eqTrans (radius_power P D i hD)
  ipra_split!
  · unfold U
    ipra_pos with [hB, hP]
  · exact strict
  · exact (qmul_congr (.eqRefl _) read).eqTrans
      (radius_multiply B (succ B) (pw P i) (pw D i) (Common.one_le_succ B) (pw_one_le hD i))

/-- Read the mesh's actual packed parameter and obtain its exact
rational base. Integer U and V are available to the clipped suffix. -/
theorem literal_node_ratio (grid : Grid) (x A F Q K i : PTm n)
    (hB : Γ ⊢[PRAAx] le one (Grid.scalarAt grid.denominator x))
    (hF : Γ ⊢[PRAAx] le one F) (hQ : Γ ⊢[PRAAx] le one Q) :
    let B := Grid.scalarAt grid.denominator x
    let U := nodeNumerator B A F Q K i
    let V := nodeDenominator B A F Q K i
    Γ ⊢[PRAAx] le one U ⋏ lt U V ⋏
      nodeBase grid (pairT x (multiplier A F Q K)) i ≐ radiusPoint U V := by
  intro B U V
  let u := multiplier A F Q K
  let p := pairT x u
  have head : Γ ⊢[PRAAx] Grid.scalarAt grid.denominator (fstT p) ≐ B :=
    Prf.eqCongr grid.denominator (fun _ => fst_pair x u)
  ipra_rcases node_ratio B A F Q K i hB hF hQ as ⟨h1, h2, h3⟩
  ipra_split!
  · exact h1
  · exact h2
  · exact (qmul_congr (radius_congr head (congrSucc head))
      (congrAp2 powerF (.eqRefl i) (snd_pair x u))).eqTrans h3

/-- The normalized departure from one cannot be smaller than the
coarse center departure, regardless of the fine observation clock. -/
theorem node_gap_budget (B A F Q K i : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hQ : Γ ⊢[PRAAx] le one Q) :
    let U := nodeNumerator B A F Q K i
    let V := nodeDenominator B A F Q K i
    Γ ⊢[PRAAx] le V (succ B*monus V U) := by
  intro U V
  let P := pw (multiplierNumerator A F Q K) i
  let D := pw (multiplierDenominator A F Q K) i
  have hn := pw_le_pw i (multiplier_ratio A F Q K hF hQ).andE₂.andE₁
  have gap := (combined_gap B (succ B) P D (le_succ_self B) hn).eqTrans
    (congrAdd ((congrMul (Common.monus_of_eq (succ_eq_add_one B)) (.eqRefl D)).eqTrans (one_mul D)) (.eqRefl _))
  unfold U V nodeNumerator nodeDenominator
  ipra_le! with [gap]

/-- Both combined suffix rates inherit the same explicit lower gap
from the coarse center, even at independently refined physical nodes. -/
theorem suffix_rate_gap_budget (B A F Q K i X Y : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hF : Γ ⊢[PRAAx] le one F) (hQ : Γ ⊢[PRAAx] le one Q)
    (hXY : Γ ⊢[PRAAx] le X Y) :
    let U := nodeNumerator B A F Q K i
    let V := nodeDenominator B A F Q K i
    Γ ⊢[PRAAx] le (V*Y) (succ B*monus (V*Y) (U*X)) := by
  intro U V
  have uv : Γ ⊢[PRAAx] le U V := by ipra_le! with [(node_ratio B A F Q K i hB hF hQ).andE₂.andE₁]
  have first := mul_le_mul_right Y (node_gap_budget B A F Q K i hF hQ)
  have second := mul_le_mul_left (succ B) (gap_covers_common_mass U V X Y uv hXY)
  ipra_le! with [first, second]

private theorem power_series_congr (f : PTm 2) {N M x y b c : PTm n}
    (hN : Γ ⊢[PRAAx] N ≐ M) (hx : Γ ⊢[PRAAx] x ≐ y) (hb : Γ ⊢[PRAAx] b ≐ c) :
    Γ ⊢[PRAAx] powerSeries f N x b ≐ powerSeries f M y c := by
  unfold powerSeries
  exact GaussianRationalFiniteSum.sum_index_congr _ hN (congrPairT hx hb)

/-- At the actual positive rational mesh node, the signed sample has
exact integer series columns over one common denominator. -/
theorem literal_signed_node_at_ratio (grid : Grid) (horizon : PTm 1) (fpos fneg : PTm 2)
    (x A F Q K j : PTm n) (hB : Γ ⊢[PRAAx] le one (Grid.scalarAt grid.denominator x))
    (hF : Γ ⊢[PRAAx] le one F) (hQ : Γ ⊢[PRAAx] le one Q)
    (hj : Γ ⊢[PRAAx] lt j (succ (Grid.scalarAt grid.order x))) :
    let B := Grid.scalarAt grid.denominator x
    let U := nodeNumerator B A F Q K j
    let V := nodeDenominator B A F Q K j
    let p := pairT x (multiplier A F Q K)
    let N := Grid.scalarAt horizon x
    let g := geometricGrid grid horizon
    Γ ⊢[PRAAx] entry (signedSamples (amplitudeBody g fpos) (amplitudeBody g fneg) p
      (Grid.scalarAt horizon (fstT p)) (Grid.scalarAt grid.order (fstT p))) j ≐
      qmul (nodeScale grid horizon x)
        (qsub (radiusPoint (geometricNumerator fpos N x U V) (pw V N))
          (radiusPoint (geometricNumerator fneg N x U V) (pw V N))) := by
  intro B U V p N g
  let y := fstT p
  have hy : Γ ⊢[PRAAx] y ≐ x := fst_pair x (multiplier A F Q K)
  have hN : Γ ⊢[PRAAx] Grid.scalarAt horizon y ≐ N := Prf.eqCongr horizon (fun _ => hy)
  have hm : Γ ⊢[PRAAx] Grid.scalarAt grid.order y ≐ Grid.scalarAt grid.order x :=
    Prf.eqCongr grid.order (fun _ => hy)
  have read := signed_node_as_power_series grid horizon fpos fneg p j
    (lt_congr (.eqRefl j) (congrSucc hm.eqSymm) hj)
  ipra_rcases literal_node_ratio grid x A F Q K j hB hF hQ as ⟨h1, h2, hb⟩
  have hV : Γ ⊢[PRAAx] le one V := by ipra_le! with [h1, h2]
  have scale : Γ ⊢[PRAAx] nodeScale grid horizon y ≐ nodeScale grid horizon x := by
    ipra_congr (nodeScale grid horizon (var 0) : PTm 1) with [hy]
  have now := qsub_congr (power_series_congr fpos hN hy hb) (power_series_congr fneg hN hy hb)
  exact read.eqTrans ((qmul_congr scale now).eqTrans
    (qmul_congr (.eqRefl _) (signed_series_at_ratio fpos fneg N x U V hV)))

/-- Transfer a comparison of two actual physical mesh bases to their
normalized negative suffix factors. Both grids and the error clock may
be chosen independently. -/
theorem literal_negative_suffix_factor_distance (first second : Grid)
    (x y A F Q K i A' F' Q' K' j X Y E H : PTm n)
    (hfirst : Γ ⊢[PRAAx] le one (Grid.scalarAt first.denominator x))
    (hsecond : Γ ⊢[PRAAx] le one (Grid.scalarAt second.denominator y))
    (hF : Γ ⊢[PRAAx] le one F) (hQ : Γ ⊢[PRAAx] le one Q)
    (hF' : Γ ⊢[PRAAx] le one F') (hQ' : Γ ⊢[PRAAx] le one Q')
    (hY : Γ ⊢[PRAAx] le one Y) (hH : Γ ⊢[PRAAx] le one H) (hxy : Γ ⊢[PRAAx] le X Y)
    (near : Γ ⊢[PRAAx] distanceBounded (nodeBase first (pairT x (multiplier A F Q K)) i)
      (nodeBase second (pairT y (multiplier A' F' Q' K')) j) E H) :
    let B := Grid.scalarAt first.denominator x
    let D := Grid.scalarAt second.denominator y
    let U := nodeNumerator B A F Q K i
    let V := nodeDenominator B A F Q K i
    let W := nodeNumerator D A' F' Q' K' j
    let Z := nodeDenominator D A' F' Q' K' j
    Γ ⊢[PRAAx] distanceBounded (radiusPoint (monus V U*Y) (monus (V*Y) (U*X)))
      (radiusPoint (monus Z W*Y) (monus (Z*Y) (W*X))) (E*succ B+succ B*succ D*E) H := by
  intro B D U V W Z
  ipra_rcases literal_node_ratio first x A F Q K i hfirst hF hQ as ⟨a1, huv, hae⟩
  ipra_rcases literal_node_ratio second y A' F' Q' K' j hsecond hF' hQ' as ⟨b1, hwz, hbe⟩
  have hV : Γ ⊢[PRAAx] le one V := by ipra_le! with [a1, huv]
  have hZ : Γ ⊢[PRAAx] le one Z := by ipra_le! with [b1, hwz]
  have low := suffix_rate_gap_budget B A F Q K i X Y hfirst hF hQ hxy
  have low' := suffix_rate_gap_budget D A' F' Q' K' j X Y hsecond hF' hQ' hxy
  exact negative_suffix_factor_distance U V W Z X Y (succ B) (succ D) E H hV hZ hY
    (Common.one_le_succ B) (Common.one_le_succ D) hH huv hwz hxy low low'
    (by ipra_dist_congr near with [hae, hbe])

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaRationalMeshBase

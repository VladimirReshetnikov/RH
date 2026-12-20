import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianNaturalPowerSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaSignedSampleJet
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianNaturalPowerSeriesBounds
import IPRADerivations.Core.BinderTactics

/-! The literal gamma mesh samples are scaled finite power series.
The central geometric ratio and the node-specific rate form a single base. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricPowerSeries

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNaturalFraction (radius_scale_left)
open GaussianNaturalPowerSeries (powerRow powerSeries power_series_row)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (subst_scalarAt)
open SignedGammaGeometricWeights (geometricGrid)
open SignedGammaLiteralMomentReadback (amplitudeBody)
open SignedGammaGeometricAmplitudeBound
  (amplitude_as_geometric_row sourceBound weightDenominator subst_weightDenominator)
open SignedGammaGeometricDifferences (rowBody row_at sample term)
open SignedGammaSignedSampleJet (signedSamples signed_sample_at)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr subst_radiusPoint)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (power_composition power_product)
open GaussianRationalReciprocal (power powerF power_zero)
open GaussianRationalRoundedPower (distance_mul_left_one multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nodeBase (grid : Grid) (p j : PTm n) : PTm n :=
  let S := Grid.scalarAt grid.denominator (fstT p)
  qmul (radiusPoint S (succ S)) (power (sndT p) j)

def nodeScale (grid : Grid) (horizon : PTm 1) (x : PTm n) : PTm n :=
  let S := Grid.scalarAt grid.denominator x
  let K := Grid.scalarAt grid.order x
  let N := Grid.scalarAt horizon x
  radiusPoint (pw (Grid.scalarAt grid.scale x) K*pw S K*weightDenominator S N) one

ipra_subst nodeBase [subst_scalarAt]
ipra_subst nodeScale [subst_scalarAt, pw, subst_ap2, subst_weightDenominator]

private theorem term_at_node (grid : Grid) (horizon : PTm 1) (f : PTm 2) (p i j : PTm n)
    (hi : Γ ⊢[PRAAx] le i (Grid.scalarAt horizon (fstT p))) :
    let x := fstT p
    let F := amplitudeBody (geometricGrid grid horizon) f
    Γ ⊢[PRAAx] term F i p j zero ≐ qmul (nodeScale grid horizon x)
      (qmul (radiusPoint (inst2 f i x) one) (power (nodeBase grid p j) i)) := by
  intro x F
  let S := Grid.scalarAt grid.denominator x; let K := Grid.scalarAt grid.order x
  let N := Grid.scalarAt horizon x; let a := Grid.scalarAt grid.scale x
  let P := pw a K*pw S K*weightDenominator S N
  let W := power (radiusPoint S (succ S)) i; let u := sndT p; let X := power (power u i) j
  have scale : Γ ⊢[PRAAx] radiusPoint (inst2 f i x*pw a K*pw S K*weightDenominator S N) one ≐
      qmul (nodeScale grid horizon x) (radiusPoint (inst2 f i x) one) :=
    ((radius_scale_left P (inst2 f i x) one (le_refl one)).eqTrans
      (radius_congr (by unfold P; ipra_ring) (.eqRefl _))).eqSymm
  have common : Γ ⊢[PRAAx] qmul W X ≐ power (nodeBase grid p j) i :=
    (qmul_congr (.eqRefl W) ((power_composition u i j).eqTrans
      ((congrAp2 powerF (mul_comm i j) (.eqRefl u)).eqTrans (power_composition u j i).eqSymm))).eqTrans
      (power_product _ (power u j) i).eqSymm
  exact ((qmul_congr (.eqRefl _) (power_zero _)).eqTrans (qmul_one_right _ (qmul_canonical _ _))).eqTrans
    ((qmul_congr ((amplitude_as_geometric_row grid horizon f i x hi).eqTrans
      (qmul_congr scale (.eqRefl W))) (.eqRefl X)).eqTrans
      ((qmul_associative (qmul _ _) W X).eqTrans
        ((qmul_congr (.eqRefl _) common).eqTrans (qmul_associative _ _ (power _ i)))))

/-- Every literal unsigned sample is the original finite power series
at the mesh node, multiplied by the fixed normalization. -/
theorem sample_as_power_series (grid : Grid) (horizon : PTm 1) (f : PTm 2) (p j : PTm n) :
    let x := fstT p
    let N := Grid.scalarAt horizon x
    let F := amplitudeBody (geometricGrid grid horizon) f
    Γ ⊢[PRAAx] sample F p N j zero ≐
      qmul (nodeScale grid horizon x) (powerSeries f N x (nodeBase grid p j)) := by
  intro x N F
  let T := rowBody F; let U := powerRow f; let y := pairT p (pairT j zero)
  let b := nodeBase grid p j; let c := nodeScale grid horizon x; let z := pairT x b
  refine (GaussianRationalFiniteSum.sum_congr_bounded T (multiplyBody U) N y (pairT c z) ?_).eqTrans
    (sum_multiply U c N z)
  ipra_enter [hi] using [x,N,y,z,b,c,subst_pairT,subst_fstT,subst_nodeBase,subst_nodeScale,subst_scalarAt]
  let p' := Syn.shift p; let j' := Syn.shift j; let x' := fstT p'; let i : PTm (n+1) := var 0
  refine (row_at F p' i j' zero).eqTrans ((term_at_node grid horizon f p' i j' (le_of_lt hi)).eqTrans ?_)
  exact ((multiply_body_at U (nodeScale grid horizon x') i (pairT x' (nodeBase grid p' j'))).eqTrans
    (qmul_congr (.eqRefl _) (power_series_row f i x' (nodeBase grid p' j')))).eqSymm

/-- The signed mesh entry is exactly the scaled difference of the two
finite series at the same combined base. -/
theorem signed_node_as_power_series (grid : Grid) (horizon : PTm 1) (fpos fneg : PTm 2)
    (p j : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ (Grid.scalarAt grid.order (fstT p)))) :
    let x := fstT p
    let N := Grid.scalarAt horizon x
    let K := Grid.scalarAt grid.order x
    let g := geometricGrid grid horizon
    Γ ⊢[PRAAx] entry (signedSamples (amplitudeBody g fpos) (amplitudeBody g fneg) p N K) j ≐
      qmul (nodeScale grid horizon x)
        (qsub (powerSeries fpos N x (nodeBase grid p j)) (powerSeries fneg N x (nodeBase grid p j))) := by
  intro x N K g
  exact (signed_sample_at (amplitudeBody g fpos) (amplitudeBody g fneg) p N K j hj).eqTrans
    ((qsub_congr (sample_as_power_series grid horizon fpos p j)
      (sample_as_power_series grid horizon fneg p j)).eqTrans (multiplication_difference _ _ _))

export GaussianNaturalPowerSeriesBounds (power_series_distance scaledColumn power_series_scale)

/-- Transfer a fine-clock base error to the actual signed sample
while keeping the literal coefficient scale and the original cutoff. -/
theorem signed_node_distance (grid : Grid) (horizon : PTm 1) (fpos fneg : PTm 2)
    (p j w R E Q Upos Uneg : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (succ (Grid.scalarAt grid.order (fstT p))))
    (hR : Γ ⊢[PRAAx] le one R) (hQ : Γ ⊢[PRAAx] le one Q)
    (hz : Γ ⊢[PRAAx] bounded (nodeBase grid p j) R one) (hw : Γ ⊢[PRAAx] bounded w R one)
    (hnear : Γ ⊢[PRAAx] distanceBounded (nodeBase grid p j) w E Q)
    (hpos : Γ ⊢[PRAAx] sourceBound fpos (Grid.scalarAt horizon (fstT p)) (fstT p) Upos)
    (hneg : Γ ⊢[PRAAx] sourceBound fneg (Grid.scalarAt horizon (fstT p)) (fstT p) Uneg) :
    let x := fstT p
    let N := Grid.scalarAt horizon x
    let K := Grid.scalarAt grid.order x
    let S := Grid.scalarAt grid.denominator x
    let C := pw (Grid.scalarAt grid.scale x) K*pw S K*weightDenominator S N
    let g := geometricGrid grid horizon
    Γ ⊢[PRAAx] distanceBounded
      (entry (signedSamples (amplitudeBody g fpos) (amplitudeBody g fneg) p N K) j)
      (qmul (nodeScale grid horizon x) (qsub (powerSeries fpos N x w) (powerSeries fneg N x w)))
      (C*(N*((Upos+Uneg)*(N*pw R N*E)))) Q := by
  intro x N K S C g
  let z := nodeBase grid p j; let T := N*pw R N*E
  exact distance_congr (signed_node_as_power_series grid horizon fpos fneg p j hj).eqSymm
    (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] C*(N*(Upos*T)+N*(Uneg*T)) ≐ C*(N*((Upos+Uneg)*T))) (.eqRefl _)
    (distance_mul_left_one hQ (radius_bounded C one (le_refl one))
      (distance_difference_same (powerSeries fpos N x z) (powerSeries fneg N x z)
        (powerSeries fpos N x w) (powerSeries fneg N x w) (N*(Upos*T)) (N*(Uneg*T)) Q hQ
        (power_series_distance fpos N x z w R E Q Upos hR hQ hz hw hnear hpos)
        (power_series_distance fneg N x z w R E Q Uneg hR hQ hz hw hnear hneg)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricPowerSeries

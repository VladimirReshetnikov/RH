import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianNaturalPowerSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaSignedSampleJet
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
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
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply termsEqual)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalMetric (bounded distanceBounded qsub shift_bounded_one shift_distanceBounded)
open GaussianRationalPowerDifference (budget power_distance_bound)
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
  refine (GaussianRationalFiniteSum.sum_congr_bounded T (multiplyBody U) N y (pairT c z) (.allI (.impI ?_))).eqTrans
    (sum_multiply U c N z)
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let x' := fstT (s p)
  let Δ := lt i (Grid.scalarAt horizon x') :: Γ.map Fm.shift
  have back : Δ ⊢[PRAAx] qmul (nodeScale grid horizon x')
      (qmul (radiusPoint (inst2 f i x') one) (power (nodeBase grid (s p) (s j)) i)) ≐
      inst2 (multiplyBody U) i (pairT (nodeScale grid horizon x') (pairT x' (nodeBase grid (s p) (s j)))) :=
    ((multiply_body_at U (nodeScale grid horizon x') i _).eqTrans
      (qmul_congr (.eqRefl _) (power_series_row f i x' _))).eqSymm
  simpa only [T,U,F,Δ,s,i,x',x,y,z,b,c,N,Syn.shift,subst_pairT,subst_fstT,subst_nodeBase,
    subst_nodeScale,subst_scalarAt,PTm.subst_zero] using
    (row_at F (s p) i (s j) zero).eqTrans
      ((term_at_node (Γ := Δ) grid horizon f (s p) i (s j) (le_of_lt Prf.hyp0)).eqTrans back)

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

/-- Moving the base of the finite series costs one uniform power
difference per original row. The coefficients and cutoff are unchanged. -/
theorem power_series_distance (f : PTm 2) (N x z w R E Q U : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hQ : Γ ⊢[PRAAx] le one Q)
    (hz : Γ ⊢[PRAAx] bounded z R one) (hw : Γ ⊢[PRAAx] bounded w R one)
    (hnear : Γ ⊢[PRAAx] distanceBounded z w E Q) (hSource : Γ ⊢[PRAAx] sourceBound f N x U) :
    Γ ⊢[PRAAx] distanceBounded (powerSeries f N x z) (powerSeries f N x w) (N*(U*(N*pw R N*E))) Q := by
  let F := powerRow f; let A := U*(N*pw R N*E)
  refine GaussianRationalRiemannRefinement.sum_distance F F N (pairT x z) (pairT x w) A Q hQ ?_
  ipra_enter [hi]
  let s (t : PTm n) := Syn.shift t; let i : PTm (n+1) := var 0
  let Δ := lt i (s N) :: Γ.map Fm.shift
  have hQ' : Δ ⊢[PRAAx] le one (s Q) := (Order.shift_one_le hQ).wk
  have amp : Δ ⊢[PRAAx] bounded (radiusPoint (inst2 f i (s x)) one) (s U) one :=
    bounded_radius_mono_one (hSource.allOpen.wk.impE hi) (radius_bounded _ one (le_refl one))
  have pure := power_distance_bound (s z) (s w) (s R) (s E) (s Q) i hQ'
    (shift_bounded_one hz).wk (shift_bounded_one hw).wk (shift_distanceBounded hnear).wk
  have before : Δ ⊢[PRAAx] le (pred i) i :=
    le_congr ((monus_succ i zero).eqTrans (congrPred (monus_zero i))) (.eqRefl _) (Common.monus_le_self i one)
  have size : Δ ⊢[PRAAx] le (budget (s R) (s E) i) (s N*pw (s R) (s N)*s E) :=
    mul_le_mul_right (s E) (Common.mul_le_mul (le_of_lt hi)
      (pw_le_pw_exp (Order.shift_one_le hR).wk (le_trans before (le_of_lt hi))))
  simpa only [Δ,s,i,F,A,Syn.shift,subst_pairT,PTm.subst_mul,pw,subst_ap2] using
    distance_congr (power_series_row (Γ := Δ) f i (s x) (s z)).eqSymm
      (power_series_row f i (s x) (s w)).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hQ' (mul_le_mul_left (s U) size) (distance_mul_left_one hQ' amp pure))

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

/-- Scale a natural coefficient column by a scalar program on its
common input. -/
def scaledColumn (s : PTm 1) (f : PTm 2) : PTm 2 := Grid.scalarAt s (var 1)*f

theorem power_series_scale (s : PTm 1) (f : PTm 2) (N x b : PTm n) :
    Γ ⊢[PRAAx] powerSeries (scaledColumn s f) N x b ≐
      qmul (radiusPoint (Grid.scalarAt s x) one) (powerSeries f N x b) := by
  let F := powerRow f; let y := pairT x b; let a := radiusPoint (Grid.scalarAt s x) one
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqTrans (sum_multiply F a N y)
  unfold termsEqual; ipra_enter [index] using [y,a,subst_pairT,subst_scalarAt,subst_radiusPoint]
  let sh (t : PTm n) := Syn.shift t; let i : PTm (n+1) := var 0
  let C := Grid.scalarAt s (sh x); let u := radiusPoint C one; let d := power (sh b) i
  let Δ := lt i (sh N) :: Γ.map Fm.shift
  have src : Δ ⊢[PRAAx] inst2 (powerRow (scaledColumn s f)) i (pairT (sh x) (sh b)) ≐
      qmul (radiusPoint (C*inst2 f i (sh x)) one) d := by
    simpa only [C,scaledColumn,inst2,PTm.subst_mul,subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      power_series_row (Γ := Δ) (scaledColumn s f) i (sh x) (sh b)
  have scale : Δ ⊢[PRAAx] qmul u (radiusPoint (inst2 f i (sh x)) one) ≐ radiusPoint (C*inst2 f i (sh x)) one :=
    radius_scale_left C (inst2 f i (sh x)) one (le_refl one)
  exact src.eqTrans ((qmul_congr scale.eqSymm (.eqRefl d)).eqTrans ((qmul_associative u _ d).eqTrans
    ((qmul_congr (.eqRefl u) (power_series_row f i (sh x) (sh b)).eqSymm).eqTrans
      (multiply_body_at F u i (pairT (sh x) (sh b))).eqSymm)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricPowerSeries

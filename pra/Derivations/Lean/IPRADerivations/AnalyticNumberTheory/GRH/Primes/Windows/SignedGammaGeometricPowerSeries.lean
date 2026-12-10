import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaSignedSampleJet

import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianCommonDenominatorSum
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Core.BinderTactics

/-! The literal gamma mesh samples are scaled finite power series.
The central geometric ratio and the node-specific rate form a single base. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricPowerSeries

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (subst_scalarAt)
open SignedGammaGeometricWeights (geometricGrid)
open SignedGammaLiteralMomentReadback (amplitudeBody)
open SignedGammaGeometricAmplitudeBound
  (amplitude_as_geometric_row sourceBound weightDenominator subst_weightDenominator)
open SignedGammaGeometricDifferences (rowBody row_at sample term)
open SignedGammaSignedSampleJet (signedSamples signed_sample_at)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply radius_power subst_radiusPoint)
open GaussianCommonDenominatorSum (radiusBody radiusData radius_body_at radius_sum subst_radiusData)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum sum_multiply termsEqual)
open GaussianRationalHorner (qadd qmul qmul_canonical subst_qmul)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalMetric (bounded distanceBounded qsub shift_bounded_one shift_distanceBounded)
open GaussianRationalPowerDifference (budget power_distance_bound)
open GaussianRationalPowerAlgebra (power_composition power_product qmul_commutative)
open GaussianRationalReciprocal (power powerF power_zero subst_power)
open GaussianRationalRoundedPower (distance_mul_left_one multiplication_difference)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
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

private def powerRow (f : PTm 2) : PTm 2 :=
  qmul (radiusPoint (inst2 f (var 0) (fstT (var 1))) one) (power (sndT (var 1)) (var 0))

def powerSeries (f : PTm 2) (N x b : PTm n) : PTm n := sum (powerRow f) N (pairT x b)

private theorem power_row_at (f : PTm 2) (i x b : PTm n) :
    Γ ⊢[PRAAx] inst2 (powerRow f) i (pairT x b) ≐
      qmul (radiusPoint (inst2 f i x) one) (power b i) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x b] (powerRow f) ≐ _
  simp only [powerRow,subst_qmul,subst_radiusPoint,subst_power,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,one,PTm.subst_succ,PTm.subst_zero]
  ipra_congr
    (qmul (radiusPoint (inst2 f (var 0) (var 1)) one) (power (var 2) (var 0)) : PTm 3)
    with [.eqRefl i,fst_pair x b,snd_pair x b]

/-- Read the exact finite series row under the buffer's input pairing. -/
theorem power_series_row (f : PTm 2) (i x b : PTm n) :
    Γ ⊢[PRAAx] inst2 (powerRow f) i (pairT x b) ≐
      qmul (radiusPoint (inst2 f i x) one) (power b i) :=
  power_row_at f i x b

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
    ((radius_multiply P one (inst2 f i x) one (le_refl one) (le_refl one)).eqTrans
      (radius_congr (by unfold P; ipra_ring) (one_mul one))).eqSymm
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
      (qmul_congr (.eqRefl _) (power_row_at f i x' _))).eqSymm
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

def geometricNumeratorData (N x U V : PTm n) : PTm n :=
  pairT x (pairT N (pairT U V))

ipra_subst geometricNumeratorData

def geometricNumeratorBody (f : PTm 2) : PTm 2 :=
  let p := var 1
  let i := var 0
  let x := fstT p
  let data := sndT p
  let N := fstT data
  let U := fstT (sndT data)
  let V := sndT (sndT data)
  inst2 f i x*pw U i*pw V (monus N i)

/-- The unweighted coefficients share the exact natural geometric
numerators U^i V^(N−i) at a rational base U/V. -/
def geometricNumerator (f : PTm 2) (N x U V : PTm n) : PTm n :=
  ap2 (sumF (geometricNumeratorBody f)) N (geometricNumeratorData N x U V)

theorem geometric_numerator_row (f : PTm 2) (i N x U V : PTm n) :
    Γ ⊢[PRAAx] inst2 (geometricNumeratorBody f) i (geometricNumeratorData N x U V) ≐
      inst2 f i x*pw U i*pw V (monus N i) := by
  let p := geometricNumeratorData N x U V
  have tail : Γ ⊢[PRAAx] sndT p ≐ pairT N (pairT U V) := snd_pair _ _
  have head : Γ ⊢[PRAAx] fstT p ≐ x := fst_pair _ _
  have uv := tail.sndE
  change Γ ⊢[PRAAx] Syn.subst ![i,p] (geometricNumeratorBody f) ≐ _
  simp only [geometricNumeratorBody,subst_inst2,PTm.subst_mul,PTm.subst_monus,pw,subst_ap2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrMul (congrMul (by ipra_congr (inst2 f (var 0) (var 1) : PTm 2) with [.eqRefl i, head])
    (congrAp2 powF (.eqRefl i) uv.fstE)) (congrAp2 powF (congrMonus tail.fstE (.eqRefl i)) uv.sndE)

private theorem rational_power_row (f : PTm 2) (i N x U V : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] inst2 (powerRow f) i (pairT x (radiusPoint U V)) ≐
      radiusPoint (inst2 (geometricNumeratorBody f) i (geometricNumeratorData N x U V)) (pw V N) := by
  let a := inst2 f i x; let W := pw V (monus N i); have hp := pw_one_le hV i
  have split : Γ ⊢[PRAAx] pw V N ≐ pw V i*W :=
    (congrAp2 powF (eq_add_of_le hi) (.eqRefl _)).eqTrans (pw_add V i (monus N i))
  have product := (radius_multiply a one (pw U i) (pw V i) (le_refl one) hp).eqTrans
    (radius_congr (.eqRefl _) (one_mul _))
  exact ((power_row_at f i x (radiusPoint U V)).eqTrans (qmul_congr (.eqRefl _) (radius_power U V i hV))).eqTrans
    (product.eqTrans ((radius_rescale (a*pw U i) (pw V i) W hp (pw_one_le hV (monus N i))).eqSymm.eqTrans
      (radius_congr (geometric_numerator_row f i N x U V).eqSymm split.eqSymm)))

/-- An arbitrary rational base with positive denominator has an exact
denominator-cleared readback without altering the original coefficients or cutoff. -/
theorem power_series_at_ratio (f : PTm 2) (N x U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] powerSeries f N x (radiusPoint U V) ≐
      radiusPoint (geometricNumerator f N x U V) (pw V N) := by
  let F := powerRow f; let G := geometricNumeratorBody f; let D := pw V N
  let p := pairT x (radiusPoint U V); let q := geometricNumeratorData N x U V
  refine (GaussianRationalFiniteSum.sum_congr_bounded F (radiusBody G) N p (radiusData one D q)
    (.allI (.impI ?_))).eqTrans ((radius_sum G one D q N (pw_one_le hV N)).eqTrans (radius_congr (one_mul _) (.eqRefl _)))
  let s (t : PTm n) := Syn.shift t; let i : PTm (n+1) := var 0
  let D' := pw (s V) (s N); let q' := geometricNumeratorData (s N) (s x) (s U) (s V)
  let Δ := lt i (s N) :: Γ.map Fm.shift
  have dst : Δ ⊢[PRAAx] inst2 (radiusBody G) i (radiusData one D' q') ≐ radiusPoint (inst2 G i q') D' :=
    (radius_body_at G one D' q' i).eqTrans (radius_congr (one_mul _) (.eqRefl _))
  simpa only [Δ,s,i,D',q',F,G,D,p,q,Syn.shift,subst_geometricNumeratorData,subst_radiusPoint,
    subst_radiusData,subst_pairT,pw,subst_ap2,one,PTm.subst_succ,PTm.subst_zero] using
    (rational_power_row (Γ := Δ) f i (s N) (s x) (s U) (s V) (Order.shift_one_le hV).wk (le_of_lt Prf.hyp0)).eqTrans
      dst.eqSymm

/-- At every rational node the two signed series use the same
cleared denominator, hence the same original clipped cutoffs can be
used on both integer columns. -/
theorem signed_series_at_ratio (fpos fneg : PTm 2) (N x U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] qsub (powerSeries fpos N x (radiusPoint U V)) (powerSeries fneg N x (radiusPoint U V)) ≐
      qsub (radiusPoint (geometricNumerator fpos N x U V) (pw V N))
        (radiusPoint (geometricNumerator fneg N x U V) (pw V N)) :=
  qsub_congr (power_series_at_ratio fpos N x U V hV) (power_series_at_ratio fneg N x U V hV)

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
    distance_congr (power_row_at (Γ := Δ) f i (s x) (s z)).eqSymm
      (power_row_at f i (s x) (s w)).eqSymm (.eqRefl _) (.eqRefl _)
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

/-- Equal natural coefficients on the original finite horizon give
exactly the same numerical power series at the supplied base. -/
theorem power_series_coefficients_congr (f g : PTm 2) (N x b : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] powerSeries f N x b ≐ powerSeries g N x b := by
  unfold powerSeries; apply GaussianRationalFiniteSum.sum_congr_bounded; unfold termsEqual
  ipra_enter [index] using [subst_pairT]
  let s (t : PTm n) := Syn.shift t; let i : PTm (n+1) := var 0
  exact (power_row_at f i (s x) (s b)).eqTrans
    ((qmul_congr (radius_congr (rows.allOpen.wk.impE index) (.eqRefl _)) (.eqRefl _)).eqTrans
      (power_row_at g i (s x) (s b)).eqSymm)

/-- Add natural coefficients before the power series or add the two
numerical series at a common base. -/
theorem power_series_add (f g : PTm 2) (N x b : PTm n) :
    Γ ⊢[PRAAx] powerSeries (f+g) N x b ≐ qadd (powerSeries f N x b) (powerSeries g N x b) := by
  let F := powerRow f; let G := powerRow g; let y := pairT x b
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqTrans (GaussianRationalFiniteSum.sum_add F G N y)
  unfold termsEqual; ipra_enter [index] using [y,subst_pairT]
  let s (t : PTm n) := Syn.shift t; let i : PTm (n+1) := var 0
  let u := radiusPoint (inst2 f i (s x)) one; let v := radiusPoint (inst2 g i (s x)) one; let d := power (s b) i
  let Δ := lt i (s N) :: Γ.map Fm.shift
  have src : Δ ⊢[PRAAx] inst2 (powerRow (f+g)) i (pairT (s x) (s b)) ≐
      qmul (radiusPoint (inst2 f i (s x)+inst2 g i (s x)) one) d := by
    simpa only [inst2,PTm.subst_add] using power_row_at (Γ := Δ) (f+g) i (s x) (s b)
  have distrib : Δ ⊢[PRAAx] qmul (qadd u v) d ≐ qadd (qmul u d) (qmul v d) :=
    (qmul_commutative (qadd u v) d).eqTrans ((GaussianRationalCoefficientScaling.qmul_add d u v).eqTrans
      (qadd_congr (qmul_commutative d u) (qmul_commutative d v)))
  exact src.eqTrans ((qmul_congr (radius_add_same _ _ one (le_refl one)).eqSymm (.eqRefl d)).eqTrans
    (distrib.eqTrans (qadd_congr (power_row_at f i (s x) (s b)).eqSymm (power_row_at g i (s x) (s b)).eqSymm)))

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
      power_row_at (Γ := Δ) (scaledColumn s f) i (sh x) (sh b)
  have scale : Δ ⊢[PRAAx] qmul u (radiusPoint (inst2 f i (sh x)) one) ≐ radiusPoint (C*inst2 f i (sh x)) one :=
    (radius_multiply C one (inst2 f i (sh x)) one (le_refl one) (le_refl one)).eqTrans (radius_congr (.eqRefl _) (one_mul one))
  exact src.eqTrans ((qmul_congr scale.eqSymm (.eqRefl d)).eqTrans ((qmul_associative u _ d).eqTrans
    ((qmul_congr (.eqRefl u) (power_row_at f i (sh x) (sh b)).eqSymm).eqTrans
      (multiply_body_at F u i (pairT (sh x) (sh b))).eqSymm)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricPowerSeries

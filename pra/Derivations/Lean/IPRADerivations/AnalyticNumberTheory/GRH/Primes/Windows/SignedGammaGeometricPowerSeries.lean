import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaSignedSampleJet

import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianCommonDenominatorSum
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
open SignedGammaGeometricWeights (geometricGrid)
open SignedGammaLiteralMomentReadback (amplitudeBody)
open SignedGammaGeometricAmplitudeBound
  (amplitude_as_geometric_row sourceBound subst_sourceBound weightDenominator subst_weightDenominator)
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
open GaussianRationalRiemannRefinement (termsDistance)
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

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (b : PTm 1) (x : PTm n) :
    Syn.subst σ (Grid.scalarAt b x) = Grid.scalarAt b (Syn.subst σ x) := by
  simp only [Grid.scalarAt, Syn.subst_subst]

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
  let S := Grid.scalarAt grid.denominator x
  let K := Grid.scalarAt grid.order x
  let N := Grid.scalarAt horizon x
  let a := Grid.scalarAt grid.scale x
  let P := pw a K*pw S K*weightDenominator S N
  let C := nodeScale grid horizon x
  let q := radiusPoint (inst2 f i x) one
  let v := radiusPoint S (succ S)
  let u := sndT p
  let X := power (power u i) j
  let W := power v i
  let B := nodeBase grid p j
  have read := amplitude_as_geometric_row grid horizon f i x hi
  have scale : Γ ⊢[PRAAx] radiusPoint (inst2 f i x*pw a K*pw S K*weightDenominator S N) one ≐ qmul C q :=
    ((radius_multiply P one (inst2 f i x) one (le_refl one) (le_refl one)).eqTrans
      (radius_congr (by unfold P; ipra_ring) (one_mul one))).eqSymm
  have common : Γ ⊢[PRAAx] qmul W X ≐ power B i := by
    have swap : Γ ⊢[PRAAx] X ≐ power (power u j) i :=
      (power_composition u i j).eqTrans
        ((congrAp2 powerF (mul_comm i j) (.eqRefl u)).eqTrans (power_composition u j i).eqSymm)
    exact (qmul_congr (.eqRefl W) swap).eqTrans (power_product v (power u j) i).eqSymm
  let A := inst2 F i x
  have noDifference : Γ ⊢[PRAAx] term F i p j zero ≐ qmul A X :=
    (qmul_congr (.eqRefl _) (power_zero _)).eqTrans (qmul_one_right _ (qmul_canonical _ _))
  exact noDifference.eqTrans
    ((qmul_congr (read.eqTrans (qmul_congr scale (.eqRefl W))) (.eqRefl X)).eqTrans
      ((qmul_associative (qmul C q) W X).eqTrans
        ((qmul_congr (.eqRefl _) common).eqTrans (qmul_associative C q (power B i)))))

/-- Every literal unsigned sample is the original finite power series
at the mesh node, multiplied by the fixed normalization. -/
theorem sample_as_power_series (grid : Grid) (horizon : PTm 1) (f : PTm 2) (p j : PTm n) :
    let x := fstT p
    let N := Grid.scalarAt horizon x
    let F := amplitudeBody (geometricGrid grid horizon) f
    Γ ⊢[PRAAx] sample F p N j zero ≐
      qmul (nodeScale grid horizon x) (powerSeries f N x (nodeBase grid p j)) := by
  intro x N F
  let T := rowBody F
  let U := powerRow f
  let y := pairT p (pairT j zero)
  let b := nodeBase grid p j
  let c := nodeScale grid horizon x
  let z := pairT x b
  have rows : Γ ⊢[PRAAx] termsEqual T (multiplyBody U) N y (pairT c z) := by
    refine .allI (.impI ?_)
    let i : PTm (n+1) := var 0
    let p' := Syn.shift p
    let j' := Syn.shift j
    let x' := fstT p'
    let N' := Grid.scalarAt horizon x'
    let b' := nodeBase grid p' j'
    let c' := nodeScale grid horizon x'
    let y' := pairT p' (pairT j' zero)
    let z' := pairT x' b'
    let Δ := lt i N' :: Γ.map Fm.shift
    have read : Δ ⊢[PRAAx] inst2 T i y' ≐ term F i p' j' zero := row_at F p' i j' zero
    have align := term_at_node (Γ := Δ) grid horizon f p' i j' (le_of_lt Prf.hyp0)
    have back : Δ ⊢[PRAAx] qmul c' (qmul (radiusPoint (inst2 f i x') one) (power b' i)) ≐
        inst2 (multiplyBody U) i (pairT c' z') :=
      ((multiply_body_at U c' i z').eqTrans
        (qmul_congr (.eqRefl c') (power_row_at f i x' b'))).eqSymm
    simpa only [T,U,F,Δ,i,p',j',x',y',N',b',c',z',x,y,z,b,c,N,Syn.shift,
      subst_pairT,subst_fstT,subst_nodeBase,subst_nodeScale,subst_scalarAt,PTm.subst_zero]
      using read.eqTrans (align.eqTrans back)
  exact (GaussianRationalFiniteSum.sum_congr_bounded T (multiplyBody U) N y (pairT c z) rows).eqTrans
    (sum_multiply U c N z)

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
  have head : Γ ⊢[PRAAx] fstT p ≐ x := fst_pair _ _
  have tail : Γ ⊢[PRAAx] sndT p ≐ pairT N (pairT U V) := snd_pair _ _
  have count : Γ ⊢[PRAAx] fstT (sndT p) ≐ N := (congrFst tail).eqTrans (fst_pair _ _)
  have uv : Γ ⊢[PRAAx] sndT (sndT p) ≐ pairT U V := (congrSnd tail).eqTrans (snd_pair _ _)
  have u : Γ ⊢[PRAAx] fstT (sndT (sndT p)) ≐ U := (congrFst uv).eqTrans (fst_pair _ _)
  have v : Γ ⊢[PRAAx] sndT (sndT (sndT p)) ≐ V := (congrSnd uv).eqTrans (snd_pair _ _)
  change Γ ⊢[PRAAx] Syn.subst ![i,p] (geometricNumeratorBody f) ≐ _
  simp only [geometricNumeratorBody,subst_inst2,PTm.subst_mul,PTm.subst_monus,pw,subst_ap2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have coefficient : Γ ⊢[PRAAx] inst2 f i (fstT p) ≐ inst2 f i x := by
    ipra_congr (inst2 f (var 0) (var 1) : PTm 2) with [.eqRefl i,head]
  exact congrMul (congrMul coefficient (congrAp2 powF (.eqRefl i) u))
    (congrAp2 powF (congrMonus count (.eqRefl i)) v)

private theorem rational_power_row (f : PTm 2) (i N x U V : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] inst2 (powerRow f) i (pairT x (radiusPoint U V)) ≐
      radiusPoint (inst2 (geometricNumeratorBody f) i (geometricNumeratorData N x U V)) (pw V N) := by
  let a := inst2 f i x
  let W := pw V (monus N i)
  have split : Γ ⊢[PRAAx] pw V N ≐ pw V i*W :=
    (congrAp2 powF (eq_add_of_le hi) (.eqRefl _)).eqTrans (pw_add V i (monus N i))
  have hp := pw_one_le hV i
  have row := (power_row_at f i x (radiusPoint U V)).eqTrans
    (qmul_congr (.eqRefl _) (radius_power U V i hV))
  have product := (radius_multiply a one (pw U i) (pw V i) (le_refl one) hp).eqTrans
    (radius_congr (.eqRefl _) (one_mul _))
  have expand := (radius_rescale (a*pw U i) (pw V i) W hp
    (pw_one_le hV (monus N i))).eqSymm
  exact row.eqTrans (product.eqTrans (expand.eqTrans
    (radius_congr (geometric_numerator_row f i N x U V).eqSymm split.eqSymm)))

/-- An arbitrary rational base with positive denominator has an exact
denominator-cleared readback without altering the original coefficients or cutoff. -/
theorem power_series_at_ratio (f : PTm 2) (N x U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] powerSeries f N x (radiusPoint U V) ≐
      radiusPoint (geometricNumerator f N x U V) (pw V N) := by
  let F := powerRow f
  let G := geometricNumeratorBody f
  let D := pw V N
  let p := pairT x (radiusPoint U V)
  let q := geometricNumeratorData N x U V
  have rows : Γ ⊢[PRAAx] termsEqual F (radiusBody G) N p (radiusData one D q) := by
    refine .allI (.impI ?_)
    let i : PTm (n+1) := var 0
    let N' := Syn.shift N
    let x' := Syn.shift x
    let U' := Syn.shift U
    let V' := Syn.shift V
    let D' := pw V' N'
    let q' := geometricNumeratorData N' x' U' V'
    let Δ := lt i N' :: Γ.map Fm.shift
    have hV' : Δ ⊢[PRAAx] le one V' := (Order.shift_one_le hV).wk
    have src := rational_power_row (Γ := Δ) f i N' x' U' V' hV' (le_of_lt Prf.hyp0)
    have dst : Δ ⊢[PRAAx] inst2 (radiusBody G) i (radiusData one D' q') ≐
        radiusPoint (inst2 G i q') D' :=
      (radius_body_at G one D' q' i).eqTrans (radius_congr (one_mul _) (.eqRefl _))
    simpa only [Δ,i,x',N',U',V',D',q',F,G,D,p,q,Syn.shift,subst_geometricNumeratorData,subst_radiusPoint,
      subst_radiusData,subst_pairT,pw,subst_ap2,one,PTm.subst_succ,PTm.subst_zero] using src.eqTrans dst.eqSymm
  exact (GaussianRationalFiniteSum.sum_congr_bounded F (radiusBody G) N p (radiusData one D q) rows).eqTrans
    ((radius_sum G one D q N (pw_one_le hV N)).eqTrans (radius_congr (one_mul _) (.eqRefl _)))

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
  let F := powerRow f
  let A := U*(N*pw R N*E)
  have rows : Γ ⊢[PRAAx] termsDistance F F N (pairT x z) (pairT x w) A Q := by
    refine .allI (.impI ?_)
    let i : PTm (n+1) := var 0
    let x' := Syn.shift x
    let z' := Syn.shift z
    let w' := Syn.shift w
    let N' := Syn.shift N
    let R' := Syn.shift R
    let E' := Syn.shift E
    let Q' := Syn.shift Q
    let U' := Syn.shift U
    let Δ := lt i N' :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i N' := Prf.hyp0
    have hR' : Δ ⊢[PRAAx] le one R' := (Order.shift_one_le hR).wk
    have hQ' : Δ ⊢[PRAAx] le one Q' := (Order.shift_one_le hQ).wk
    have source : Γ.map Fm.shift ⊢[PRAAx] sourceBound f N' x' U' := by
      simpa only [Fm.shift,Syn.shift,subst_sourceBound,N',x',U'] using hSource.shift
    have source_at : Γ.map Fm.shift ⊢[PRAAx] lt i N' ⟶ le (inst2 f i x') U' := by
      simpa [sourceBound] using source.allE i
    let A' := inst2 f i x'
    have amp : Δ ⊢[PRAAx] bounded (radiusPoint A' one) U' one :=
      bounded_radius_mono_one (.impE source_at.wk hi) (radius_bounded A' one (le_refl one))
    have pure := power_distance_bound z' w' R' E' Q' i hQ'
      (shift_bounded_one hz).wk (shift_bounded_one hw).wk (shift_distanceBounded hnear).wk
    have before : Δ ⊢[PRAAx] le (pred i) i :=
      le_congr ((monus_succ i zero).eqTrans (congrPred (monus_zero i))) (.eqRefl _)
        (Common.monus_le_self i one)
    have size : Δ ⊢[PRAAx] le (budget R' E' i) (N'*pw R' N'*E') :=
      mul_le_mul_right E' (Common.mul_le_mul (le_of_lt hi)
        (pw_le_pw_exp hR' (le_trans before (le_of_lt hi))))
    have estimate := distance_radius_mono_same hQ' (mul_le_mul_left U' size)
      (distance_mul_left_one hQ' amp pure)
    have point := distance_congr (power_row_at (Γ := Δ) f i x' z').eqSymm
      (power_row_at f i x' w').eqSymm (.eqRefl _) (.eqRefl _) estimate
    simpa only [Δ,i,F,A,x',z',w',N',R',E',Q',U',Syn.shift,subst_pairT,PTm.subst_mul,pw,subst_ap2] using point
  exact GaussianRationalRiemannRefinement.sum_distance F F N (pairT x z) (pairT x w) A Q hQ rows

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
  let z := nodeBase grid p j
  let T := N*pw R N*E
  have pos := power_series_distance fpos N x z w R E Q Upos hR hQ hz hw hnear hpos
  have neg := power_series_distance fneg N x z w R E Q Uneg hR hQ hz hw hnear hneg
  have diff := distance_difference_same (powerSeries fpos N x z) (powerSeries fneg N x z)
    (powerSeries fpos N x w) (powerSeries fneg N x w) (N*(Upos*T)) (N*(Uneg*T)) Q hQ pos neg
  have scale : Γ ⊢[PRAAx] bounded (nodeScale grid horizon x) C one := radius_bounded C one (le_refl one)
  have total : Γ ⊢[PRAAx] C*(N*(Upos*T)+N*(Uneg*T)) ≐ C*(N*((Upos+Uneg)*T)) := by ipra_ring
  exact distance_congr (signed_node_as_power_series grid horizon fpos fneg p j hj).eqSymm
    (.eqRefl _) total (.eqRefl _) (distance_mul_left_one hQ scale diff)

/-- Equal natural coefficients on the original finite horizon give
exactly the same numerical power series at the supplied base. -/
theorem power_series_coefficients_congr (f g : PTm 2) (N x b : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] powerSeries f N x b ≐ powerSeries g N x b := by
  unfold powerSeries
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold termsEqual
  ipra_enter [index] using [subst_pairT]
  let i : PTm (n+1) := var 0
  let x' := Syn.shift x
  let b' := Syn.shift b
  have coeff := rows.allOpen.wk.impE index
  exact (power_row_at f i x' b').eqTrans
    ((qmul_congr (radius_congr coeff (.eqRefl _)) (.eqRefl _)).eqTrans (power_row_at g i x' b').eqSymm)

/-- Add natural coefficients before the power series or add the two
numerical series at a common base. -/
theorem power_series_add (f g : PTm 2) (N x b : PTm n) :
    Γ ⊢[PRAAx] powerSeries (f+g) N x b ≐ qadd (powerSeries f N x b) (powerSeries g N x b) := by
  let F := powerRow f
  let G := powerRow g
  let y := pairT x b
  have rows : Γ ⊢[PRAAx] termsEqual (powerRow (f+g)) (GaussianRationalFiniteSum.addBody F G) N y y := by
    unfold termsEqual
    ipra_enter [index] using [y,subst_pairT]
    let i : PTm (n+1) := var 0
    let x' := Syn.shift x
    let b' := Syn.shift b
    let u := radiusPoint (inst2 f i x') one
    let v := radiusPoint (inst2 g i x') one
    let d := power b' i
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    have src : Δ ⊢[PRAAx] inst2 (powerRow (f+g)) i (pairT x' b') ≐
        qmul (radiusPoint (inst2 f i x'+inst2 g i x') one) d := by
      simpa only [inst2,PTm.subst_add] using power_row_at (Γ := Δ) (f+g) i x' b'
    have distrib : Δ ⊢[PRAAx] qmul (qadd u v) d ≐ qadd (qmul u d) (qmul v d) :=
      (qmul_commutative (qadd u v) d).eqTrans
        ((GaussianRationalCoefficientScaling.qmul_add d u v).eqTrans
          (qadd_congr (qmul_commutative d u) (qmul_commutative d v)))
    exact src.eqTrans ((qmul_congr (radius_add_same _ _ one (le_refl one)).eqSymm (.eqRefl d)).eqTrans
      (distrib.eqTrans (qadd_congr (power_row_at f i x' b').eqSymm (power_row_at g i x' b').eqSymm)))
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ rows).eqTrans
    (GaussianRationalFiniteSum.sum_add F G N y)

/-- Scale a natural coefficient column by a scalar program on its
common input. -/
def scaledColumn (s : PTm 1) (f : PTm 2) : PTm 2 := Grid.scalarAt s (var 1)*f

theorem power_series_scale (s : PTm 1) (f : PTm 2) (N x b : PTm n) :
    Γ ⊢[PRAAx] powerSeries (scaledColumn s f) N x b ≐
      qmul (radiusPoint (Grid.scalarAt s x) one) (powerSeries f N x b) := by
  let F := powerRow f
  let y := pairT x b
  let a := radiusPoint (Grid.scalarAt s x) one
  have rows : Γ ⊢[PRAAx] termsEqual (powerRow (scaledColumn s f)) (multiplyBody F) N y (pairT a y) := by
    unfold termsEqual
    ipra_enter [index] using [y,a,subst_pairT,subst_scalarAt,subst_radiusPoint]
    let i : PTm (n+1) := var 0
    let x' := Syn.shift x
    let b' := Syn.shift b
    let C := Grid.scalarAt s x'
    let u := radiusPoint C one
    let v := radiusPoint (inst2 f i x') one
    let d := power b' i
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    have src : Δ ⊢[PRAAx] inst2 (powerRow (scaledColumn s f)) i (pairT x' b') ≐
        qmul (radiusPoint (C*inst2 f i x') one) d := by
      simpa only [C,scaledColumn,inst2,PTm.subst_mul,subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
        power_row_at (Γ := Δ) (scaledColumn s f) i x' b'
    have scale : Δ ⊢[PRAAx] qmul u v ≐ radiusPoint (C*inst2 f i x') one :=
      (radius_multiply C one (inst2 f i x') one (le_refl one) (le_refl one)).eqTrans (radius_congr (.eqRefl _) (one_mul one))
    exact src.eqTrans ((qmul_congr scale.eqSymm (.eqRefl d)).eqTrans ((qmul_associative u v d).eqTrans
      ((qmul_congr (.eqRefl u) (power_row_at f i x' b').eqSymm).eqTrans
        (multiply_body_at F u i (pairT x' b')).eqSymm)))
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ rows).eqTrans (sum_multiply F a N y)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricPowerSeries

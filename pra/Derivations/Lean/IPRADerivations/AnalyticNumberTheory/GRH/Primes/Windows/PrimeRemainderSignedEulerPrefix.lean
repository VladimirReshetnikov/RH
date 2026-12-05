import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSignedEulerProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerConvolution

/-! The actual weighted finite prefix after the ordinary and signed
quadratic columns have been projected at their respective moduli. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSignedEulerPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalReciprocal (power bound_congr bounded_product_one)
open GaussianRationalMetric (bounded distanceBounded subst_qsub)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalFiniteSum (sum subst_sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianCoefficientNameBounds (unit_positive)
open GeneratedExponentTables (count subst_count)
open StandardGaussianFiniteFolds (naturalPoint)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue)
open PrimeRemainderGeometricHinge (lastCutoff arithmeticCoefficient)
open PrimeRemainderObservedEntryFold (Observation sampledBody)
open PrimeRemainderEntryFold (weightedBody)
open PrimeRemainderEulerPrefixReadback (selectedBody selected_at sampled_fold_as_euler_prefix)
open PrimeRemainderEulerWeightReadback (realEulerRow subst_realEulerRow)
open PrimeRemainderSignedEulerProjection (clearingCount projectedSelector selector_projection)
open PrimeRemainderTwistColumnFold (columnInput observedBody subst_columnInput)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open RetainedCharacterColumnCancellation (relativeColumnPrecision subst_relativeColumnPrecision)
open RetainedCharacterColumn (characterColumn columnData)
open GaussianHarmonicLogarithmName (clock subst_clock)
open GammaEulerConstantName (mesh)
open ComplexQuarticVariation (weight weight_bound)
open RetainedEulerWeightedProduct (logWeight)
open ComplexPhase (logSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (a : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt a x) = scalarAt a (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem subst_characterColumn {m : ℕ} (σ : Fin n → PTm m) (q p t : PTm n) :
    Syn.subst σ (characterColumn q p t) =
      characterColumn (Syn.subst σ q) (Syn.subst σ p) (Syn.subst σ t) := by
  simp only [characterColumn,columnData,subst_qadd,subst_naturalPoint,subst_eqb,subst_ex2,subst_sum,
    subst_count,subst_pairT,PTm.subst_succ,PTm.subst_zero]

private theorem subst_projectedSelector {m : ℕ} (σ : Fin n → PTm m) (q d p t : PTm n) :
    Syn.subst σ (projectedSelector q d p t) =
      projectedSelector (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ p) (Syn.subst σ t) := by
  simp only [projectedSelector,subst_qsub,subst_qadd,subst_qmul,subst_characterColumn,
    subst_naturalPoint,subst_sum,subst_columnInput,PTm.subst_succ,PTm.subst_mul,subst_count]

private theorem subst_clearingCount {m : ℕ} (σ : Fin n → PTm m) (q d : PTm n) :
    Syn.subst σ (clearingCount q d) = clearingCount (Syn.subst σ q) (Syn.subst σ d) := by
  simp only [clearingCount,PTm.subst_mul,PTm.subst_succ,subst_count]

private def observedWeight (data : Observation) (t x : PTm n) : PTm n :=
  realEulerRow (pw (scalarAt data.grid.scale x) (num 3)) (scalarAt data.weightClock x)
    (clock (scalarAt data.logarithmClock x)) (scalarAt data.order x) t

ipra_subst observedWeight [subst_realEulerRow,subst_scalarAt,subst_clock,pw,subst_ap2,PTm.subst_num]

private def projectedRow (data : Observation) (smoothing : SmoothingData) (t x p : PTm n) : PTm n :=
  qmul (observedWeight data t x) (projectedSelector (scalarAt smoothing.modulus x) (scalarAt smoothing.twist x) p t)

ipra_subst projectedRow [subst_observedWeight,subst_projectedSelector,subst_scalarAt]

/-- Actual column-weighted Euler rows; the first integer in the prefix
is one. The input stores the phase clock and the original observation. -/
def projectedBody (data : Observation) (smoothing : SmoothingData) : PTm 2 :=
  projectedRow data smoothing (succ (var 0)) (sndT (var 1)) (fstT (var 1))

private theorem projected_at (data : Observation) (smoothing : SmoothingData) (i x p : PTm n) :
    Γ ⊢[PRAAx] inst2 (projectedBody data smoothing) i (pairT p x) ≐ projectedRow data smoothing (succ i) x p := by
  simp only [projectedBody,inst2,subst_projectedRow,subst_fstT,subst_sndT,PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (projectedRow data smoothing (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl (succ i),snd_pair p x,fst_pair p x] using [subst_projectedRow]

private def rowCap (b k : PTm n) : PTm n := b*(pw b k)

private theorem observed_weight_bounded (data : Observation) (t x b : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hb : Γ ⊢[PRAAx] le t (pw two b)) :
    Γ ⊢[PRAAx] bounded (observedWeight data t x) (rowCap b (scalarAt data.order x)) one := by
  let E := pw (scalarAt data.grid.scale x) (num 3)
  let K := scalarAt data.weightClock x
  let l := clock (scalarAt data.logarithmClock x)
  let k := scalarAt data.order x
  have hW : Γ ⊢[PRAAx] bounded (weight K (succ E) E t) one one :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (unit_positive K) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm
        (rw_le K (succ E) E t)) (weight_bound K (succ E) E t)
  have hP := GaussianRationalPowerDifference.bounded_power_integer (logSample l t) b k
    (NonprincipalHarmonicLogDyadicBound.log_sample_bounded l t b ht hb)
  have inner := bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) (bounded_product_one hW hP)
  exact bounded_product_one (RetainedPrimePowerConvolution.log_weight_bound l t b hb) inner

private theorem scale_as_natural (a b : PTm n) : Γ ⊢[PRAAx]
    qmul (naturalPoint a) (naturalPoint b) ≐ naturalPoint (a*b) := by
  have point (t : PTm n) : Γ ⊢[PRAAx] GaussianRationalNaturalScale.naturalPoint t ≐ naturalPoint t :=
    PrincipalMeanFreeTable.natural_radius t
  exact (qmul_congr (point a).eqSymm (point b).eqSymm).eqTrans
    ((GaussianRationalNaturalScale.natural_point_mul a b).eqTrans (point (a*b)))

private theorem reference_at (data : Observation) (smoothing : SmoothingData) (i x : PTm n) :
    let q := scalarAt smoothing.modulus x
    let d := scalarAt smoothing.twist x
    let D := naturalPoint (clearingCount q d)
    let t := succ i
    Γ ⊢[PRAAx] inst2 (multiplyBody (shiftBody (selectedBody data smoothing))) i (pairT D x) ≐
      qmul (observedWeight data t x) (naturalPoint (clearingCount q d*twistedResidue d q t)) := by
  intro q d D t
  refine (multiply_body_at _ D i x).eqTrans ?_
  rw [inst2_shiftBody,selected_at]
  let T := naturalPoint (twistedResidue d q t)
  change Γ ⊢[PRAAx] qmul D (qmul T (observedWeight data t x)) ≐ _
  exact (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr (scale_as_natural _ _) (.eqRefl _)).eqTrans (qmul_commutative _ _))

private def projectionCost (q d b k : PTm n) : PTm n :=
  rowCap b k*(clearingCount q d*(one+two*(q*d)))

/-- Sum the checked selector error over the positive prefix at the actual
clocks. A dyadic cutoff cap bounds all logarithmic orders and the
literal root weights are at most one. -/
theorem projected_prefix (data : Observation) (smoothing : SmoothingData) (X x p s b : PTm n)
    (hX : Γ ⊢[PRAAx] le X (pw two b))
    (hq : Γ ⊢[PRAAx] le one (scalarAt smoothing.modulus x))
    (hd : Γ ⊢[PRAAx] le one (scalarAt smoothing.twist x))
    (hQ : Γ ⊢[PRAAx] le two (scalarAt smoothing.modulus x*scalarAt smoothing.twist x))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision (scalarAt smoothing.modulus x) s)) p)
    (hP : Γ ⊢[PRAAx] le (phasePrecisionFloor
      (relativeColumnPrecision (scalarAt smoothing.modulus x*scalarAt smoothing.twist x) s)) p) :
    let q := scalarAt smoothing.modulus x
    let d := scalarAt smoothing.twist x
    let D := naturalPoint (clearingCount q d)
    Γ ⊢[PRAAx] distanceBounded (sum (projectedBody data smoothing) X (pairT p x))
      (qmul D (sum (shiftBody (selectedBody data smoothing)) X x))
      (X*projectionCost q d b (scalarAt data.order x)) (pw two s) := by
  intro q d D
  let f := projectedBody data smoothing
  let g := shiftBody (selectedBody data smoothing)
  let A := projectionCost q d b (scalarAt data.order x)
  let E := pw two s
  have rows : Γ ⊢[PRAAx] termsDistance f (multiplyBody g) X (pairT p x) (pairT D x) A E := by
    refine .allI (.impI ?_)
    let i : PTm (n+1) := var 0
    let T := succ i
    let y := Syn.shift x
    let u := Syn.shift p
    let v := Syn.shift s
    let c := Syn.shift b
    let Q := scalarAt smoothing.modulus y
    let d' := scalarAt smoothing.twist y
    let Δ := lt i (Syn.shift X)::Γ.map Fm.shift
    have cap : Δ ⊢[PRAAx] le (Syn.shift X) (pw two c) := by
      simpa only [Δ,c,Fm.shift,Syn.shift,subst_le,pw,subst_ap2,two,one,PTm.subst_succ,PTm.subst_zero] using hX.shift.wk
    have qpos : Δ ⊢[PRAAx] le one Q := by
      simpa only [Δ,Q,y,Syn.shift,subst_scalarAt] using (Order.shift_one_le hq).wk
    have dpos : Δ ⊢[PRAAx] le one d' := by
      simpa only [Δ,d',y,Syn.shift,subst_scalarAt] using (Order.shift_one_le hd).wk
    have prod : Δ ⊢[PRAAx] le two (Q*d') := by
      simpa only [Δ,Q,d',y,Fm.shift,Syn.shift,subst_le,subst_scalarAt,PTm.subst_mul,
        two,one,PTm.subst_succ,PTm.subst_zero] using hQ.shift.wk
    have pu : Δ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision Q v)) u := by
      simpa only [Δ,Q,y,v,u,Fm.shift,Syn.shift,subst_le,subst_scalarAt,subst_phasePrecisionFloor,
        subst_relativeColumnPrecision] using hp.shift.wk
    have pu' : Δ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision (Q*d') v)) u := by
      simpa only [Δ,Q,d',y,v,u,Fm.shift,Syn.shift,subst_le,subst_scalarAt,subst_phasePrecisionFloor,
        subst_relativeColumnPrecision,PTm.subst_mul] using hP.shift.wk
    have tpos : Δ ⊢[PRAAx] le one T := Common.one_le_succ i
    have tmax : Δ ⊢[PRAAx] le T (pw two c) := le_trans Prf.hyp0 cap
    have compared := distance_mul_left_one (unit_positive v)
      (observed_weight_bounded data T y c tpos tmax)
      (selector_projection Q d' u v T tpos qpos dpos prod pu pu')
    have row := distance_congr (projected_at data smoothing i y u).eqSymm
      (reference_at data smoothing i y).eqSymm (.eqRefl _) (.eqRefl _) compared
    simpa only [f,g,A,D,q,d,E,GaussianCoefficientNameBounds.unit,projectionCost,rowCap,Q,d',y,v,u,c,Δ,i,Syn.shift,subst_pairT,subst_scalarAt,
      subst_naturalPoint,subst_clearingCount,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,PTm.subst_zero,pw,
      subst_ap2,one,two] using row
  exact distance_congr (.eqRefl _) (sum_multiply g D X x) (.eqRefl _) (.eqRefl _)
    (GaussianRationalRiemannRefinement.sum_distance f (multiplyBody g) X (pairT p x) (pairT D x) A E
      (unit_positive s) rows)

/-- Compare the original observed prime-window fold directly to the
positive projected Euler prefix by clearing the original factorials
and the two augmented character counts. -/
theorem sampled_fold_projection (data : Observation) (smoothing : SmoothingData) (x p s b : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hH : Γ ⊢[PRAAx] le one (scalarAt data.length x))
    (hN : Γ ⊢[PRAAx] le (scalarAt (lastCutoff data.grid (pred data.length)) x) (scalarAt smoothing.cutoff x))
    (hM : Γ ⊢[PRAAx] scalarAt smoothing.mesh x ≐ mesh (clock (scalarAt data.logarithmClock x)))
    (hL : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*scalarAt smoothing.cutoff x) (scalarAt smoothing.horizon x))
    (hb : Γ ⊢[PRAAx] le (scalarAt (lastCutoff data.grid (pred data.length)) x) (pw two b))
    (hq : Γ ⊢[PRAAx] le one (scalarAt smoothing.modulus x))
    (hd : Γ ⊢[PRAAx] le one (scalarAt smoothing.twist x))
    (hQ : Γ ⊢[PRAAx] le two (scalarAt smoothing.modulus x*scalarAt smoothing.twist x))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision (scalarAt smoothing.modulus x) s)) p)
    (hP : Γ ⊢[PRAAx] le (phasePrecisionFloor
      (relativeColumnPrecision (scalarAt smoothing.modulus x*scalarAt smoothing.twist x) s)) p) :
    let q := scalarAt smoothing.modulus x
    let d := scalarAt smoothing.twist x
    let N := scalarAt smoothing.cutoff x
    let X := scalarAt (lastCutoff data.grid (pred data.length)) x
    let F := fact N*fact (scalarAt smoothing.horizon x)
    let target := sum (weightedBody (arithmeticCoefficient smoothing) (sampledBody data)) (succ N) x
    Γ ⊢[PRAAx] distanceBounded (qmul (naturalPoint F) (sum (projectedBody data smoothing) X (pairT p x)))
      (qmul (naturalPoint (clearingCount q d)) target)
      (F*(X*projectionCost q d b (scalarAt data.order x))) (pw two s) := by
  intro q d N X F target
  let D := naturalPoint (clearingCount q d)
  let Z := naturalPoint F
  let S := sum (shiftBody (selectedBody data smoothing)) X x
  have projection := projected_prefix data smoothing X x p s b hb hq hd hQ hp hP
  have scaled := distance_mul_left_one (unit_positive s) (CharacterPiRadius.natural_point_bounded F) projection
  have right : Γ ⊢[PRAAx] qmul Z (qmul D S) ≐ qmul D target :=
    (qmul_associative Z D S).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative Z D) (.eqRefl _)).eqTrans
        ((qmul_associative D Z S).eqTrans
          (qmul_congr (.eqRefl _) (sampled_fold_as_euler_prefix data smoothing x hS hH hN hM hL).eqSymm)))
  exact distance_congr (.eqRefl _) right (.eqRefl _) (.eqRefl _) scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSignedEulerPrefix

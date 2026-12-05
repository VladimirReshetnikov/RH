import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFineMeanAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterRow

/-! The original signed local observation and the independent Euler
and pole-center mean use the same augmented character rows. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFineNamedMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianFastValueCut (distance_difference_same difference_identity)
open GaussianNameArithmetic (sum_difference sum_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qadd qmul qzero)
open GaussianRationalMetric (distanceBounded qnegative qnegative_canonical qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (qone)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qzero_add reverse_difference)
open GeneratedExponentTables (count)
open PrimeRemainderCenteredTransform (transform)
open PrimeRemainderFineMeanAlgebra
  (rowSum row_sum_transform transformData transform_add transform_subtract normalized_mean_transform)
open PrimeRemainderLocalMeshNamedRows (retainedFloorClock retained_local_against_named_operands principal_local_against_named_operands)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement)
open PrimeRemainderPhysicalLocalTail (physicalPoint)
open PrimeRemainderPrincipalLogDerivative (reportLength)
open PrimeRemainderRetainedLocalRows (normalizedValue valueBody valueData value_at)
open PrimeRemainderSignedLocalMean
  (baseOrdinals base_ordinal_at signedObservation normalizedObservation meanFactor meanCorrection mean_factor_bound principalValue)
open PrimeRemainderTwistOrdinal (table)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst RetainedMobiusRightStripLower.denominatorLinear [GaussianDyadicPrefixBounds.subst_capLinear]
ipra_subst PrimeRemainderLocalMeshNamedRows.retainedFloor
ipra_subst retainedFloorClock

/-- The four independent late-stage payments for a single original
retained chart. -/
def retainedClocks (r p c s q o J b m : PTm n) : Fm PTm n :=
  le (PrimeRemainderRetainedRealLogDerivative.taylorStage r q o J (b+m) b) (clock s) ⋏
    le (PrimeRemainderRetainedRealLogDerivative.progressionPrecision r q o (b+m) b) p ⋏
      le (PrimeRemainderRetainedLogDerivative.quotientClock r q o J) s ⋏
        le (PrimeRemainderRetainedLogDerivative.quotientClock r q o J)
          (PrimeRemainderRetainedLogDerivative.quotientClock c q o J)

/-- The same progression and pole-center clocks pay both retained
operands at each original base ordinal. -/
def prefixClocks (r p c sBase sTwist q d J b m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (count (Syn.shift q)) ⟶
    retainedClocks (Syn.shift r) (Syn.shift p) (Syn.shift c) (Syn.shift sBase)
      (Syn.shift q) (var 0) (Syn.shift J) (Syn.shift b) (Syn.shift m) ⋏
    retainedClocks (Syn.shift r) (Syn.shift p) (Syn.shift c) (Syn.shift sTwist)
      (Syn.shift q*Syn.shift d) (entry (table (Syn.shift q) (Syn.shift d)) (var 0))
        (Syn.shift J) (Syn.shift b) (Syn.shift m))

private def pairBody : PTm 2 :=
  qsub (inst2 valueBody (var 0) (fstT (var 1))) (inst2 valueBody (var 0) (sndT (var 1)))

private theorem pair_at (x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 pairBody i (pairT x y) ≐ qsub (inst2 valueBody i x) (inst2 valueBody i y) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x y] pairBody ≐ _
  simp only [pairBody,GaussianRationalMetric.subst_qsub,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact qsub_congr (congrInst2 valueBody (.eqRefl i) (fst_pair x y)) (congrInst2 valueBody (.eqRefl i) (snd_pair x y))

private theorem pair_sum (x y N : PTm n) : Γ ⊢[PRAAx]
    sum pairBody N (pairT x y) ≐ qsub (sum valueBody N x) (sum valueBody N y) := by
  let P : Fm PTm (n+1) := sum pairBody (var 0) (pairT (Syn.shift x) (Syn.shift y)) ≐
    qsub (sum valueBody (var 0) (Syn.shift x)) (sum valueBody (var 0) (Syn.shift y))
  ipra_qfind_at N with P [P]
  · exact (GaussianRationalFiniteSum.sum_zero pairBody (pairT x y)).eqTrans
      (((qsub_congr (GaussianRationalFiniteSum.sum_zero valueBody x)
        (GaussianRationalFiniteSum.sum_zero valueBody y)).eqTrans
          (GaussianCoefficientNormOrder.qsub_self qzero)).eqSymm)
  · let i : PTm (n+1) := var 0
    let X := Syn.shift x
    let Y := Syn.shift y
    let Δ := P :: Γ.map Fm.shift
    have h : Δ ⊢[PRAAx] sum pairBody i (pairT X Y) ≐ qsub (sum valueBody i X) (sum valueBody i Y) := Prf.hyp0
    have pref := GaussianRationalFiniteSum.sum_succ (Γ := Δ) pairBody i (pairT X Y)
    have ends := qsub_congr (GaussianRationalFiniteSum.sum_succ (Γ := Δ) valueBody i X)
      (GaussianRationalFiniteSum.sum_succ valueBody i Y)
    exact pref.eqTrans ((qadd_congr h (pair_at X Y i)).eqTrans
      ((sum_difference (sum valueBody i X) (sum valueBody i Y) (inst2 valueBody i X) (inst2 valueBody i Y)).eqSymm.eqTrans
        ends.eqSymm))

private theorem negative_pair (a b : PTm n) :
    Γ ⊢[PRAAx] qsub (qnegative a) (qnegative b) ≐ qsub b a := by
  have za := qzero_add (Γ := Γ) (qnegative a) (qnegative_canonical a)
  have zb := qzero_add (Γ := Γ) (qnegative b) (qnegative_canonical b)
  exact (qsub_congr za.eqSymm zb.eqSymm).eqTrans ((difference_identity qzero a qzero b).eqTrans
    ((qsub_congr (GaussianCoefficientNormOrder.qsub_self qzero) (.eqRefl _)).eqTrans
      ((qzero_add _ (qnegative_canonical _)).eqTrans (reverse_difference a b).eqSymm)))

private def centerData (c q d J : PTm n) : PTm n := pairT (pairT q d) (pairT (pairT J c) (table q d))

ipra_subst centerData [PrimeRemainderRealMeanRows.subst_table]

private theorem prefix_point (r p c sBase sTwist q d J a g S j i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S)
    (h3 : Γ ⊢[PRAAx] le (meshBase a S+meshIncrement a g S j) (num 3*meshBase a S))
    (hfb : Γ ⊢[PRAAx] le (retainedFloorClock (meshBase a S)) sBase)
    (hft : Γ ⊢[PRAAx] le (retainedFloorClock (meshBase a S)) sTwist)
    (hi : Γ ⊢[PRAAx] lt i (count q))
    (hBase : Γ ⊢[PRAAx] retainedClocks r p c sBase q i J (meshBase a S) (meshIncrement a g S j))
    (hTwist : Γ ⊢[PRAAx] retainedClocks r p c sTwist (q*d) (entry (table q d) i) J
      (meshBase a S) (meshIncrement a g S j)) :
    let b := meshBase a S
    let m := meshIncrement a g S j
    let t := physicalPoint a g S j
    let x := valueData (q*d) J sTwist a g S j (table q d)
    let y := valueData q J sBase a g S j (baseOrdinals q)
    let f := PrimeRemainderRealMeanRows.rowBody
    let g' := PrimeRemainderCenterObservation.rowBody
    let x' := PrimeRemainderRealMeanRows.parameters p zero q d zero b m
    let y' := centerData c q d J
    let E := pw a (num 3)*(one+one)
    Γ ⊢[PRAAx] distanceBounded (inst2 pairBody i (pairT x y))
      (inst2 (PrimeRemainderFineMeanAlgebra.rowBody f g') i (transformData x' y' t)) (E+E) (unit r) := by
  intro b m t x y f g' x' y' E
  let o := entry (table q d) i
  let V := PrimeRemainderRealMeanRows.retained p q i b m
  let W := PrimeRemainderRealMeanRows.retained p (q*d) o b m
  let C := PrimeRemainderCenterObservation.retainedObservation c q i J
  let D := PrimeRemainderCenterObservation.retainedObservation c (q*d) o J
  let l := normalizedValue (q*d) o J sTwist t
  let v := normalizedValue q i J sBase t
  have hot : Γ ⊢[PRAAx] lt o (count (q*d)) :=
    (PrimeRemainderTwistValidity.twist_table_live q d i hq hd ho hc (lt_of_lt_of_le hi (le_succ_self _))).andE₁
  have hqd := positive_product _ _ hq (le_trans Common.one_le_two hd.andE₁)
  have tw := retained_local_against_named_operands r p c (q*d) o J sTwist a g S j hqd hot ha hg hS h3
    hTwist.andE₁ hTwist.andE₂.andE₁ hft hTwist.andE₂.andE₂.andE₁ hTwist.andE₂.andE₂.andE₂
  have base := retained_local_against_named_operands r p c q i J sBase a g S j hq hi ha hg hS h3
    hBase.andE₁ hBase.andE₂.andE₁ hfb hBase.andE₂.andE₂.andE₁ hBase.andE₂.andE₂.andE₂
  have actualBase := (value_at q J sBase a g S j (baseOrdinals q) i).eqTrans (by
    ipra_congr (normalizedValue (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q,base_ordinal_at q i hi,.eqRefl J,.eqRefl sBase,.eqRefl t])
  have localRead : Γ ⊢[PRAAx] inst2 pairBody i (pairT x y) ≐ qsub l v :=
    (pair_at x y i).eqTrans (qsub_congr (value_at (q*d) J sTwist a g S j (table q d) i) actualBase)
  have shiftRead : Γ ⊢[PRAAx] inst2 f i x' ≐ qsub V W :=
    (PrimeRemainderRealMeanRows.row_at p zero q d zero b m i).eqTrans
      (qsub_congr (PrimeRemainderRealMeanRows.base_retained p zero q i zero b m hi) (.eqRefl W))
  have centerRead : Γ ⊢[PRAAx] inst2 g' i y' ≐ qsub D C :=
    (PrimeRemainderCenterRow.row_at c q d J (table q d) i).eqTrans
      (qsub_congr (.eqRefl D) (PrimeRemainderCenterObservation.base_retained c q i J hi))
  have operands : Γ ⊢[PRAAx] transform (inst2 f i x') (inst2 g' i y') t ≐
      transform (qsub (qnegative W) (qnegative V)) (qsub D C) t := by
    ipra_congr (transform (var 0) (var 1) (var 2) : PTm 3)
      with [shiftRead.eqTrans (negative_pair W V).eqSymm,centerRead,.eqRefl t]
  have right := (PrimeRemainderFineMeanAlgebra.row_at f g' i x' y' t).eqTrans
    (operands.eqTrans (transform_subtract (qnegative W) (qnegative V) D C t))
  exact distance_congr localRead.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_difference_same _ _ _ _ _ _ _ (unit_positive r) tw base)

private theorem prefix_distance (r p c sBase sTwist q d J a g S j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S)
    (h3 : Γ ⊢[PRAAx] le (meshBase a S+meshIncrement a g S j) (num 3*meshBase a S))
    (hfb : Γ ⊢[PRAAx] le (retainedFloorClock (meshBase a S)) sBase)
    (hft : Γ ⊢[PRAAx] le (retainedFloorClock (meshBase a S)) sTwist)
    (hRows : Γ ⊢[PRAAx] prefixClocks r p c sBase sTwist q d J (meshBase a S) (meshIncrement a g S j)) :
    let N := count q
    let b := meshBase a S
    let m := meshIncrement a g S j
    let t := physicalPoint a g S j
    let x := valueData (q*d) J sTwist a g S j (table q d)
    let y := valueData q J sBase a g S j (baseOrdinals q)
    let sx := PrimeRemainderRealMeanRows.parameters p zero q d zero b m
    let cy := centerData c q d J
    let E := pw a (num 3)*(one+one)
    Γ ⊢[PRAAx] distanceBounded (sum pairBody N (pairT x y))
      (rowSum PrimeRemainderRealMeanRows.rowBody PrimeRemainderCenterObservation.rowBody N sx cy t)
      (N*(E+E)) (unit r) := by
  intro N b m t x y sx cy E
  let f := PrimeRemainderRealMeanRows.rowBody
  let k := PrimeRemainderCenterObservation.rowBody
  have rows : Γ ⊢[PRAAx] termsDistance pairBody (PrimeRemainderFineMeanAlgebra.rowBody f k)
      N (pairT x y) (transformData sx cy t) (E+E) (unit r) := by
    ipra_enter [hi] with [hq,hd,ho,ha,hg,hS,h3,hfb,hft] using [N,b,m,t,x,y,sx,cy,E]
    let i : PTm (n+1) := var 0
    let sh (z : PTm n) := Syn.shift z
    have gcdShift : Γ.map Fm.shift ⊢[PRAAx] gcd (sh q) (sh d) ≐ one := by
      simpa only [sh,Fm.shift,Syn.shift,Fm.subst_eq,
        LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum.subst_gcd',one,PTm.subst_succ,PTm.subst_zero] using hc.shift
    let Δ := lt i (count (sh q)) :: Γ.map Fm.shift
    let b' := meshBase (sh a) (sh S)
    let m' := meshIncrement (sh a) (sh g) (sh S) (sh j)
    have paid := Prf.impE hRows.allOpen.wk hi
    have pBase : Δ ⊢[PRAAx] retainedClocks (sh r) (sh p) (sh c) (sh sBase) (sh q) i (sh J) b' m' := by
      simpa only [sh,i,Δ,b',m',Syn.shift,PrimeRemainderLocalMeshOperands.subst_meshBase,
        PrimeRemainderLocalMeshOperands.subst_meshIncrement] using paid.andE₁
    have pTwist : Δ ⊢[PRAAx] retainedClocks (sh r) (sh p) (sh c) (sh sTwist) (sh q*sh d)
        (entry (table (sh q) (sh d)) i) (sh J) b' m' := by
      simpa only [sh,i,Δ,b',m',Syn.shift,PrimeRemainderLocalMeshOperands.subst_meshBase,
        PrimeRemainderLocalMeshOperands.subst_meshIncrement] using paid.andE₂
    exact prefix_point (sh r) (sh p) (sh c) (sh sBase) (sh sTwist) (sh q) (sh d)
      (sh J) (sh a) (sh g) (sh S) (sh j) i hq hd ho gcdShift.wk ha hg hS h3 hfb hft hi pBase pTwist
  exact GaussianRationalRiemannRefinement.sum_distance _ _ _ _ _ _ _ (unit_positive r) rows

/-- The independently sampled strict-right Euler mean and the
independently sampled pole center, both at the actual fine displacement. -/
def namedTarget (p v c q d J a g S j : PTm n) : PTm n :=
  transform (PrimeRemainderEulerMeanAlignment.eulerObservation p v q d (meshBase a S) (meshIncrement a g S j))
    (PrimeRemainderCenterObservation.center c q d J (table q d)) (physicalPoint a g S j)

set_option maxHeartbeats 1500000 in
private theorem namedTarget_readback (p v c q d J a g S j : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S) :
    let b := meshBase a S
    let m := meshIncrement a g S j
    let t := physicalPoint a g S j
    let N := count q
    let Euler := ap2 PrincipalRightVaryingMomentName.nameF v (PrincipalRightVaryingMomentName.input q (b+m) b zero zero b zero)
    let W := PrimeRemainderEulerMeanRows.finalTwist p q d b m
    let D := PrimeRemainderCenterObservation.retainedObservation c (q*d) (entry (table q d) N) J
    let P := PrimeRemainderCenterObservation.principalObservation c q J
    let A := qadd (PrimeRemainderEulerMeanRows.retainedRows p q d b m) (qsub (qsub Euler (radiusPoint b m)) W)
    let C := qadd (sum PrimeRemainderCenterObservation.rowBody N (centerData c q d J)) (qsub D P)
    Γ ⊢[PRAAx] namedTarget p v c q d J a g S j ≐
      qadd (qmul (meanFactor q) (transform A C t)) (meanCorrection q a g S j) := by
  intro b m t N Euler W D P A C
  let V := StandardGaussianFiniteFolds.naturalPoint (LeanProofs.IPRA.AnalyticNumberTheory.Totient.phi q)
  let rows := PrimeRemainderCenterObservation.rowBody
  have shiftMean : Γ ⊢[PRAAx] quotient (qsub A qone) V ≐
      PrimeRemainderEulerMeanAlignment.eulerObservation p v q d b m :=
    PrimeRemainderEulerMeanRows.with_principal_euler p q d b m Euler
  have last : Γ ⊢[PRAAx] inst2 rows N (centerData c q d J) ≐ qsub D P :=
    (PrimeRemainderCenterRow.row_at c q d J (table q d) N).eqTrans
      (qsub_congr (.eqRefl D) (PrimeRemainderCenterObservation.base_principal c q N J (.eqRefl N)))
  have centerRaw : Γ ⊢[PRAAx] sum rows (succ N) (centerData c q d J) ≐ C :=
    (GaussianRationalFiniteSum.sum_succ rows N (centerData c q d J)).eqTrans (qadd_congr (.eqRefl _) last)
  have centerMean : Γ ⊢[PRAAx] PrimeRemainderCenterObservation.center c q d J (table q d) ≐ quotient (qsub C qone) V :=
    qmul_congr (qsub_congr centerRaw (.eqRefl qone)) (.eqRefl _)
  have transport : Γ ⊢[PRAAx] namedTarget p v c q d J a g S j ≐
      transform (quotient (qsub A qone) V) (quotient (qsub C qone) V) t := by
    change Γ ⊢[PRAAx] transform (PrimeRemainderEulerMeanAlignment.eulerObservation p v q d b m)
      (PrimeRemainderCenterObservation.center c q d J (table q d)) t ≐ _
    ipra_congr (transform (var 0) (var 1) (var 2) : PTm 3) with [shiftMean.eqSymm,centerMean,.eqRefl t]
  exact transport.eqTrans (normalized_mean_transform q a g S j A C ha hg hS)

set_option maxHeartbeats 1500000 in
/-- The original normalized signed local observation is compared to
the exact independent Euler and center mean at the same physical node. -/
theorem normalized_observation_against_named_mean
    (r p v c q d J u sBase sTwist a g S j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S)
    (h3 : Γ ⊢[PRAAx] le (meshBase a S+meshIncrement a g S j) (num 3*meshBase a S))
    (hfb : Γ ⊢[PRAAx] le (retainedFloorClock (meshBase a S)) sBase)
    (hft : Γ ⊢[PRAAx] le (retainedFloorClock (meshBase a S)) sTwist)
    (hRows : Γ ⊢[PRAAx] prefixClocks r p c sBase sTwist q d J (meshBase a S) (meshIncrement a g S j))
    (hLast : Γ ⊢[PRAAx] retainedClocks r p c sTwist (q*d) (entry (table q d) (count q)) J
      (meshBase a S) (meshIncrement a g S j))
    (hNear : Γ ⊢[PRAAx] le (PrimeRemainderPrincipalRealLogDerivative.collarScale q J*meshIncrement a g S j) (meshBase a S))
    (hv : Γ ⊢[PRAAx] le (PrimeRemainderEulerMeanAlignment.principalPrecision r q (meshBase a S)) v)
    (hu : Γ ⊢[PRAAx] le (PrimeRemainderEulerMeanAlignment.principalReport r q J
      (meshBase a S) (meshIncrement a g S j)) u)
    (hcu : Γ ⊢[PRAAx] le (PrimeRemainderPrincipalLogDerivative.quotientClock r q J) u)
    (hcc : Γ ⊢[PRAAx] le (PrimeRemainderPrincipalLogDerivative.quotientClock r q J)
      (PrimeRemainderPrincipalLogDerivative.quotientClock c q J)) :
    let E := pw a (num 3)*(one+one)
    Γ ⊢[PRAAx] distanceBounded (normalizedObservation q d J (reportLength u) sBase sTwist a g S j)
      (namedTarget p v c q d J a g S j) (succ (count q)*(E+E)) (unit r) := by
  intro E
  let N := count q
  let b := meshBase a S
  let m := meshIncrement a g S j
  let t := physicalPoint a g S j
  let o := entry (table q d) N
  let x := valueData (q*d) J sTwist a g S j (table q d)
  let y := valueData q J sBase a g S j (baseOrdinals q)
  let sx := PrimeRemainderRealMeanRows.parameters p zero q d zero b m
  let cy := centerData c q d J
  let f := PrimeRemainderRealMeanRows.rowBody
  let k := PrimeRemainderCenterObservation.rowBody
  let U := unit r
  let W := PrimeRemainderEulerMeanRows.finalTwist p q d b m
  let T := PrimeRemainderCenterObservation.retainedObservation c (q*d) o J
  let P := PrimeRemainderCenterObservation.principalObservation c q J
  let Euler := ap2 PrincipalRightVaryingMomentName.nameF v (PrincipalRightVaryingMomentName.input q (b+m) b zero zero b zero)
  let pole := radiusPoint b m
  let A := qadd (PrimeRemainderEulerMeanRows.retainedRows p q d b m) (qsub (qsub Euler pole) W)
  let C := qadd (sum k N cy) (qsub T P)
  let corr := meanCorrection q a g S j
  have hU := unit_positive (Γ := Γ) r
  have nearPrefix := prefix_distance r p c sBase sTwist q d J a g S j hq hd ho hc ha hg hS h3 hfb hft hRows
  have hot := (PrimeRemainderTwistValidity.twist_table_live q d N hq hd ho hc (le_refl (succ N))).andE₁
  have hqd := positive_product _ _ hq (le_trans Common.one_le_two hd.andE₁)
  have nearTw := retained_local_against_named_operands r p c (q*d) o J sTwist a g S j hqd hot ha hg hS h3
    hLast.andE₁ hLast.andE₂.andE₁ hft hLast.andE₂.andE₂.andE₁ hLast.andE₂.andE₂.andE₂
  have h4 := le_trans h3 (mul_le_mul_right b (le_succ_self (num 3)))
  have nearP := principal_local_against_named_operands r v c q J u a g S j
    hq ha hg hS h4 hNear hv hu hcu hcc
  have nearLast := distance_difference_same _ _ _ _ _ _ _ hU nearTw nearP
  have joined := sum_distance _ _ _ _ _ _ _ hU nearPrefix nearLast
  have readLocal : Γ ⊢[PRAAx] signedObservation q d J (reportLength u) sBase sTwist a g S j ≐
      qadd (sum pairBody N (pairT x y))
        (qsub (normalizedValue (q*d) o J sTwist t) (principalValue q J (reportLength u) t)) := by
    let left := sum valueBody N x
    let right := sum valueBody N y
    let tw := normalizedValue (q*d) o J sTwist t
    let principal := principalValue q J (reportLength u) t
    have readTw := (GaussianRationalFiniteSum.sum_succ (Γ := Γ) valueBody N x).eqTrans
      (qadd_congr (.eqRefl left) (value_at (q*d) J sTwist a g S j (table q d) N))
    exact (qsub_congr readTw (.eqRefl (qadd right principal))).eqTrans
      ((sum_difference left right tw principal).eqTrans (qadd_congr (pair_sum x y N).eqSymm (.eqRefl _)))
  have lastShift : Γ ⊢[PRAAx] qsub (qnegative W) (qsub pole Euler) ≐ qsub (qsub Euler pole) W :=
    (qsub_congr (.eqRefl _) (reverse_difference Euler pole)).eqTrans (negative_pair W (qsub Euler pole))
  have readLast : Γ ⊢[PRAAx]
      qsub (transform (qnegative W) T t) (transform (qsub pole Euler) P t) ≐
      transform (qsub (qsub Euler pole) W) (qsub T P) t :=
    (transform_subtract (qnegative W) (qsub pole Euler) T P t).eqSymm.eqTrans (by
      ipra_congr (transform (var 0) (var 1) (var 2) : PTm 3) with [lastShift,.eqRefl (qsub T P),.eqRefl t])
  have readNamed : Γ ⊢[PRAAx] qadd (rowSum f k N sx cy t)
      (qsub (transform (qnegative W) T t) (transform (qsub pole Euler) P t)) ≐ transform A C t :=
    (qadd_congr (row_sum_transform f k N sx cy t) readLast).eqTrans
      (transform_add (PrimeRemainderEulerMeanRows.retainedRows p q d b m) (qsub (qsub Euler pole) W)
        (sum k N cy) (qsub T P) t).eqSymm
  have signed : Γ ⊢[PRAAx] distanceBounded
      (signedObservation q d J (reportLength u) sBase sTwist a g S j)
      (transform A C t) (succ N*(E+E)) U :=
    distance_congr readLocal.eqSymm readNamed (succ_mul N (E+E)).eqSymm (.eqRefl U) joined
  have scaled := distance_mul_left_one hU (mean_factor_bound q hq) signed
  have total := sum_distance _ _ corr corr _ zero U hU scaled (distance_refl_zero corr U hU)
  exact distance_congr (.eqRefl _) (namedTarget_readback p v c q d J a g S j ha hg hS).eqSymm
    (by ipra_ring : Γ ⊢[PRAAx] one*(succ N*(E+E))+zero ≐ succ N*(E+E)) (.eqRefl U) total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFineNamedMean

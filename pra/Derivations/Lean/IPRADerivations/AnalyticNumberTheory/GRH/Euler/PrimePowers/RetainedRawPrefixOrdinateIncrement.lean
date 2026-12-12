import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedPhaseIncrementSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightStripTail
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquarePrefixDistance
import IPRADerivations.Core.OrderTactics

/-! Sum the phase increment on the actual finite raw Dirichlet prefix with a reciprocal-square error budget. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRawPrefixOrdinateIncrement

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelCharacterSamples (sample)
open ChangedLevelPrimeFactor (primeSample)
open ChangedLevelPrimePrefix (prefixData source_row)
open ComplexQuarticVariation (weight weight_bound)
open CorrectedCharacterWeightedTail (body)
open GaussianCoefficientNameBounds (bounded_radius_mono unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianReciprocalSquarePrefixDistance (liveRows prefix_distance)
open GeneratedExponentTables (count)
open RawCharacterPrunedSampling (shortPrefix)
open RawCharacterRightStripTail (square_weight)
open RetainedPhaseIncrementSamples (errorDenominator errorNumerator linearSample literal_phase_increment
  subst_errorDenominator subst_errorNumerator)
open LocalEulerScheduledUnit (sample_unit_reserve)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def amplitude (q o c K a b N : PTm n) : PTm n :=
  qmul (sample q o c N) (weight K a b N)

ipra_subst amplitude

theorem amplitude_bound (q o c K a b N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le (two*b) a) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (amplitude q o c K a b N) two (N*N) := by
  let W := N*N
  have hW : Γ ⊢[PRAAx] le one W := by ipra_pos
  have weightBound : Γ ⊢[PRAAx] bounded (weight K a b N) one W :=
    bounded_radius_mono _ _ (unit K) _ _ (by ipra_pos) hW
      (by dsimp only [W]
          ipra_le! with [square_weight K a b N hb ha hN, Common.pw_two (Γ := Γ) N]) (weight_bound K a b N)
  have raw := bounded_product (sample q o c N) (weight K a b N) (num 65) (num 64) one W (by ipra_pos) hW
    (sample_unit_reserve q o c N hq ho hc) weightBound
  exact bounded_radius_mono _ _ _ _ _ (by ipra_pos : Γ ⊢[PRAAx] le one (num 64*W)) hW
    (by dsimp only [W]
        ipra_le!) raw

def linearRow (q o c K s a b tpos tneg D N : PTm n) : PTm n :=
  qmul (amplitude q o c K a b N) (linearSample s N tpos tneg D)

ipra_subst linearRow

/-- The same sampled real and character factors pay an inverse-square
share of the adjacent-ordinate phase error. -/
theorem row_increment (q o c K p s a b tpos tneg D N B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le N (unit B)) (hBD : Γ ⊢[PRAAx] le B D) :
    Γ ⊢[PRAAx] distanceBounded
      (qsub (primeSample q o c K p N a b (succ tpos) tneg D) (primeSample q o c K p N a b tpos tneg D))
      (linearRow q o c K s a b tpos tneg D N) (two*errorNumerator B D p s)
      (errorDenominator D p s*(N*N)) := by
  let A := amplitude q o c K a b N
  let u := ComplexPhase.sample p N (succ tpos) tneg D
  let v := ComplexPhase.sample p N tpos tneg D
  let t := linearSample s N tpos tneg D
  let C := errorNumerator B D p s
  let E := errorDenominator D p s
  let W := N*N
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos
  have step : Γ ⊢[PRAAx] qsub (primeSample q o c K p N a b (succ tpos) tneg D) (primeSample q o c K p N a b tpos tneg D) ≐
      qmul A (qsub u v) :=
    (qsub_congr (qmul_associative (sample q o c N) (weight K a b N) u).eqSymm
      (qmul_associative (sample q o c N) (weight K a b N) v).eqSymm).eqTrans (multiplication_difference A u v)
  have error := bounded_product A (qsub (qsub u v) t) two W C E (by ipra_pos) hE
    (amplitude_bound q o c K a b N hq ho hc hb ha hN) (literal_phase_increment N tpos tneg D B p s hN hD hB hBD)
  exact bound_congr ((qsub_congr step (.eqRefl _)).eqTrans (multiplication_difference A (qsub u v) t)).eqSymm
    (.eqRefl _) (mul_comm W E) error

def linearData (q o c K s a b tpos tneg D : PTm n) : PTm n :=
  pairT (pairT (pairT q o) (pairT c K)) (pairT (pairT s (pairT a b)) (pairT tpos (pairT tneg D)))

def linearBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  linearRow (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x))
    (fstT (fstT y)) (fstT (sndT (fstT y))) (sndT (sndT (fstT y)))
    (fstT (sndT y)) (fstT (sndT (sndT y))) (sndT (sndT (sndT y))) (succ (var 0))

ipra_subst linearData

theorem linear_body_at (q o c K s a b tpos tneg D i : PTm n) :
    Γ ⊢[PRAAx] inst2 linearBody i (linearData q o c K s a b tpos tneg D) ≐
      linearRow q o c K s a b tpos tneg D (succ i) := by
  let X := pairT (pairT q o) (pairT c K)
  let Y := pairT (pairT s (pairT a b)) (pairT tpos (pairT tneg D))
  have xx : Γ ⊢[PRAAx] fstT (linearData q o c K s a b tpos tneg D) ≐ X := fst_pair X Y
  have yy : Γ ⊢[PRAAx] sndT (linearData q o c K s a b tpos tneg D) ≐ Y := snd_pair X Y
  ipra_congr (linearRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) (var 9) (var 10) : PTm 11) with
    [xx.fstE.fstE, xx.fstE.sndE, xx.sndE.fstE, xx.sndE.sndE, yy.fstE.fstE, yy.fstE.sndE.fstE,
      yy.fstE.sndE.sndE, yy.sndE.fstE, yy.sndE.sndE.fstE, yy.sndE.sndE.sndE, .eqRefl _]
    using [linearBody, inst2, subst_linearRow, subst_fstT, subst_sndT, PTm.subst_succ]

/-- The literal finite prefix changes by the sampled derivative sum
with a leading error budget independent of the number of live rows. -/
theorem prefix_increment (q o c K p s a b tpos tneg D r B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le (succ r) (unit B)) (hBD : Γ ⊢[PRAAx] le B D) :
    Γ ⊢[PRAAx] distanceBounded
      (qsub (shortPrefix (succ r) q o c K p a b (succ tpos) tneg D) (shortPrefix (succ r) q o c K p a b tpos tneg D))
      (sum linearBody (succ r) (linearData q o c K s a b tpos tneg D))
      (num 4*errorNumerator B D p s) (errorDenominator D p s) := by
  let x := prefixData q o c K p a b (succ tpos) tneg D
  let y := prefixData q o c K p a b tpos tneg D
  let z := linearData q o c K s a b tpos tneg D
  let C := errorNumerator B D p s
  let E := errorDenominator D p s
  let f := GaussianRationalQuadratureDifference.differenceBody body body
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos
  have rows : Γ ⊢[PRAAx] liveRows f linearBody (succ r) (two*C) E (pairT x y) z := by
    ipra_enter [hi] with [hqs := hq, hos := ho, hcs := hc, hbs := hb, has := ha, hDs := hD, hBs := hB, hBDs := hBD]
      using [Fm.subst_eq, subst_le, PTm.subst_succ, PTm.subst_pred, GeneratedExponentTables.subst_count,
        PTm.subst_num, one, two, PTm.subst_zero, PTm.subst_mul, GaussianCoefficientNameBounds.subst_unit]
    let sh (v : PTm n) := Syn.shift v
    let i : PTm (n+1) := var 0
    let Δ := lt i (succ (sh r)) :: Γ.map Fm.shift
    have hvalue := row_increment (sh q) (sh o) (sh c) (sh K) (sh p) (sh s) (sh a) (sh b)
      (sh tpos) (sh tneg) (sh D) (succ i) (sh B) hqs hos hcs hbs has
      (Common.one_le_succ _) hDs (le_trans hi hBs) hBDs
    have next := source_row (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (succ (sh tpos)) (sh tneg) (sh D) i hqs
    have base := source_row (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh D) i hqs
    have left := (GaussianRationalQuadratureDifference.difference_body_at body body i _ _).eqTrans (qsub_congr next base)
    have right := linear_body_at (Γ := Δ) (sh q) (sh o) (sh c) (sh K) (sh s) (sh a) (sh b) (sh tpos) (sh tneg) (sh D) i
    simpa only [liveRows,sh,i,Δ,f,x,y,z,C,E,Syn.shift,subst_pairT,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,
      subst_linearData,ChangedLevelPrimePrefix.subst_prefixData,subst_errorNumerator,subst_errorDenominator] using
        distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) hvalue
  have result := prefix_distance f linearBody r (two*C) E (pairT x y) z hE rows
  exact distance_congr (GaussianRationalQuadratureDifference.finite_sum_difference body body (succ r) x y)
    (.eqRefl _) (by dsimp only [C]; ipra_ring) (.eqRefl _) result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRawPrefixOrdinateIncrement

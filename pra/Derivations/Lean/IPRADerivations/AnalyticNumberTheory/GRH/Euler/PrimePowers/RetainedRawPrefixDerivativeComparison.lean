import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedRawPrefixOrdinateIncrement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedPhaseIncrementRetiming
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerSummedConvolution
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightOrdinateDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeightRational
import IPRADerivations.Core.OrderTactics

/-! Identify the normalized increment of the actual truncated raw evaluator with the signed Dirichlet derivative. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRawPrefixDerivativeComparison

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelPrimeFactor (primeSample)
open ChangedLevelCharacterSamples (sample)
open ComplexPhase (coefficient logSample subst_coefficient)
open ComplexLogarithmRemainder (scale oneCode)
open ComplexQuarticVariation (weight)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianInverseBinomialRows (negative_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiberRightInverse (multiply_negative_right)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum sum_multiply)
open GaussianRationalHorner (ofGaussian qmul)
open GaussianRationalMetric (distanceBounded qnegative qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianReciprocalSquarePrefixDistance (liveRows prefix_distance)
open GaussianReconstructionRoots (distance_triangle)
open GeneratedExponentTables (count subst_count)
open RetainedEulerSummedConvolution (cutoffDerivative data derivativeBody derivative_body_at subst_data)
open RetainedPhaseIncrementRetiming (linear_sample_retime)
open RetainedPhaseIncrementSamples (errorDenominator errorNumerator)
open RetainedRawPrefixOrdinateIncrement (amplitude amplitude_bound linearBody linearData linearRow linear_body_at
  prefix_increment subst_linearData)
open RetainedRightOrdinateDifference (inverseOrdinateStep inverse_ordinate_step_bound ordinateStep ordinate_step_inverse)
open RawCharacterPrunedSampling (shortPrefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem line_weight_read (K b N : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] weight K (two*b) b N ≐ weight K two one N := by
  have exponent := rw_equivalent_exponents K N hb (le_refl one) (Common.mul_one_right (two*b))
  ipra_congr (ofGaussian (scale (var 0) oneCode) (var 1) : PTm 2)
    with [exponent,.eqRefl (unit K)] using [weight]

private theorem scale_linear_row (q o c K s p l v b tpos tneg D N B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hb : Γ ⊢[PRAAx] le one b) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le N (unit B)) (hvp : Γ ⊢[PRAAx] le v p) (hvl : Γ ⊢[PRAAx] le v l)
    (hps : Γ ⊢[PRAAx] le p s) (hls : Γ ⊢[PRAAx] le l s) :
    Γ ⊢[PRAAx] distanceBounded (linearRow q o c K s (two*b) b tpos tneg D N)
      (qmul (coefficient one zero D) (qmul (primeSample q o c K p N two one tpos tneg D) (logSample l N)))
      (two*(B+num 6)) (D*unit v*(N*N)) := by
  let A := amplitude q o c K (two*b) b N
  let f := ComplexPhase.sample p N tpos tneg D
  let g := logSample l N
  let z := coefficient one zero D
  have hf : Γ ⊢[PRAAx] qmul A f ≐ primeSample q o c K p N two one tpos tneg D :=
    (qmul_associative (sample q o c N) (weight K (two*b) b N) f).eqTrans
      (qmul_congr (.eqRefl _) (qmul_congr (line_weight_read K b N hb) (.eqRefl _)))
  have factors : Γ ⊢[PRAAx] qmul A (qmul z (qmul f g)) ≐ qmul z (qmul (qmul A f) g) :=
    ((qmul_associative A z (qmul f g)).eqSymm.eqTrans
      (qmul_congr (qmul_commutative A z) (.eqRefl _))).eqTrans
      ((qmul_associative z A (qmul f g)).eqTrans
        (qmul_congr (.eqRefl _) (qmul_associative A f g).eqSymm))
  have hA := amplitude_bound q o c K (two*b) b N hq ho hc hb (le_refl _) hN
  have retimed := linear_sample_retime s p l v N tpos tneg D B hN hD hB hvp hvl hps hls
  have near := distance_mul_left (by ipra_pos : Γ ⊢[PRAAx] le one (N*N))
    (by ipra_pos : Γ ⊢[PRAAx] le one (D*unit v)) hA retimed
  exact distance_congr (.eqRefl _) (factors.eqTrans (qmul_congr (.eqRefl _) (qmul_congr hf (.eqRefl _))))
    (.eqRefl _) (mul_comm (N*N) (D*unit v)) near

/-- Compare the linearized finite raw sum with the actual log-weighted
Dirichlet cutoff at common clocks, using the same fixed inverse-square sum. -/
theorem linear_prefix_retime (q o c K s p l v b tpos tneg D r B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le (succ r) (unit B))
    (hvp : Γ ⊢[PRAAx] le v p) (hvl : Γ ⊢[PRAAx] le v l) (hps : Γ ⊢[PRAAx] le p s) (hls : Γ ⊢[PRAAx] le l s) :
    Γ ⊢[PRAAx] distanceBounded (sum linearBody (succ r) (linearData q o c K s (two*b) b tpos tneg D))
      (qmul (coefficient one zero D) (cutoffDerivative q o c l K p tpos tneg D (succ r)))
      (num 4*(B+num 6)) (D*unit v) := by
  let x := linearData q o c K s (two*b) b tpos tneg D
  let y := data q o c l K p tpos tneg D
  let k := coefficient one zero D
  let f := multiplyBody derivativeBody
  let C := two*(B+num 6)
  let E := D*unit v
  have rows : Γ ⊢[PRAAx] liveRows linearBody f (succ r) C E x (pairT k y) := by
    ipra_enter [hi] with [hqs := hq, hos := ho, hcs := hc, hbs := hb, hDs := hD, hBs := hB,
      hvps := hvp, hvls := hvl, hpss := hps, hlss := hls] using
      [Fm.subst_eq, PTm.subst_succ, PTm.subst_pred, PTm.subst_num, PTm.subst_zero, subst_count, subst_unit]
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (succ (sh r)) :: Γ.map Fm.shift
    have near := scale_linear_row (sh q) (sh o) (sh c) (sh K) (sh s) (sh p) (sh l) (sh v) (sh b)
      (sh tpos) (sh tneg) (sh D) (succ i) (sh B) hqs hos hcs hbs (by ipra_pos) hDs
      (le_trans hi hBs) hvps hvls hpss hlss
    let z := coefficient one zero (sh D)
    let packet := data (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh D)
    have read := (multiply_body_at (Γ := Δ) derivativeBody z i packet).eqTrans
      (qmul_congr (.eqRefl _) (derivative_body_at (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh D) i))
    simpa only [x,y,k,f,C,E,sh,i,Δ,z,packet,one,two,Syn.shift,subst_linearData,subst_data,subst_pairT,subst_coefficient,
      subst_unit,PTm.subst_mul,PTm.subst_add,PTm.subst_num,PTm.subst_succ,PTm.subst_zero] using
      distance_congr (linear_body_at (sh q) (sh o) (sh c) (sh K) (sh s) (two*sh b) (sh b) (sh tpos) (sh tneg) (sh D) i).eqSymm
        read.eqSymm (.eqRefl _) (.eqRefl _) near
  exact distance_congr (.eqRefl _) (sum_multiply derivativeBody k (succ r) y) (by
    dsimp only [C]
    ipra_ring) (.eqRefl _) (prefix_distance linearBody f r C E x (pairT k y) (by ipra_pos) rows)

private theorem inverse_step_cancels (D d : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hd : Γ ⊢[PRAAx] GaussianRationalHorner.canonical d) :
    Γ ⊢[PRAAx] qmul (inverseOrdinateStep D) (qmul (coefficient one zero D) d) ≐ qnegative d := by
  let k := inverseOrdinateStep D
  let c := ordinateStep D
  have sign : Γ ⊢[PRAAx] qmul k (qnegative c) ≐ qnegative qone :=
    (multiply_negative_right k c).eqTrans (negative_congr (ordinate_step_inverse D hD))
  exact ((qmul_associative k (qnegative c) d).eqSymm.eqTrans (qmul_congr sign (.eqRefl _))).eqTrans
    ((GaussianInverseBinomialRows.negative_product qone d).eqSymm.eqTrans
      (negative_congr ((qmul_commutative qone d).eqTrans (qmul_one_right d hd))))

/-- At the Euler line, the actual adjacent truncated raw quotient is close to
the negative log-weighted Dirichlet cutoff. The two errors are uniform in the
number of terms once the cutoff fits under the chosen dyadic cap. -/
theorem raw_prefix_derivative (q o c K p s l v b tpos tneg D r B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q)) (hc : Γ ⊢[PRAAx] le (num 552) c)
    (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le (succ r) (unit B)) (hBD : Γ ⊢[PRAAx] le B D)
    (hvp : Γ ⊢[PRAAx] le v p) (hvl : Γ ⊢[PRAAx] le v l) (hps : Γ ⊢[PRAAx] le p s) (hls : Γ ⊢[PRAAx] le l s) :
    let E := D*unit p*unit s
    Γ ⊢[PRAAx] distanceBounded
      (qmul (inverseOrdinateStep D)
        (qsub (shortPrefix (succ r) q o c K p (two*b) b (succ tpos) tneg D)
          (shortPrefix (succ r) q o c K p (two*b) b tpos tneg D)))
      (qnegative (cutoffDerivative q o c l K p tpos tneg D (succ r)))
      (num 4*errorNumerator B D p s*unit v+num 4*(B+num 6)*E) (E*unit v) := by
  intro E
  let C := num 4*errorNumerator B D p s
  let M := num 4*(B+num 6)
  let V := cutoffDerivative q o c l K p tpos tneg D (succ r)
  have hSize := inverse_ordinate_step_bound (Γ := Γ) D
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos
  have hDE : Γ ⊢[PRAAx] le one (errorDenominator D p s) := by ipra_pos
  have hDv : Γ ⊢[PRAAx] le one (D*unit v) := by ipra_pos
  have increment := prefix_increment q o c K p s (two*b) b tpos tneg D r B hq ho hc hb (le_refl _) hD hB hBD
  have retimed := linear_prefix_retime q o c K s p l v b tpos tneg D r B hq ho hc hb hD hB hvp hvl hps hls
  have first := distance_mul_left_one hDE hSize increment
  have second := distance_mul_left_one hDv hSize retimed
  have firstPaid := distance_radius_mono _ _ _ _ C E hDE hE
    (le_of_eq_add (d := zero) (by dsimp only [E,C,errorDenominator]; ipra_ring)) first
  have secondPaid := distance_radius_mono _ _ _ _ M (unit v) hDv (by ipra_pos)
    (le_of_eq_add (d := zero) (by dsimp only [M]; ipra_ring)) second
  have can : Γ ⊢[PRAAx] GaussianRationalHorner.canonical V := by
    unfold V cutoffDerivative
    exact GaussianRationalFiniteSum.sum_canonical _ _ _
  exact distance_congr (.eqRefl _) (inverse_step_cancels D V hD can) (.eqRefl _) (.eqRefl _)
    (distance_triangle _ _ _ C E M (unit v) hE (by ipra_pos) firstPaid secondPaid)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRawPrefixDerivativeComparison

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalOriginalRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCommonMellinPolynomialSlices

/-! The compact original Mellin sum and the corresponding slice of the
shared strip polynomial use the same coefficient rows. The finite
Taylor transport is uniform over the slice. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalOriginalPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianAffineExponentialFold (rowValue valueBody valueData value_at polynomial_fold_evaluation subst_valueData)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerIntegrandName (source powerData powerF coefficient subst_coefficient)
open GaussianExponentialRealPart (squarePrecision)
open GaussianNameBounds (U subst_U)
open GaussianPositiveRationalLogarithm (logF)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul evaluate positive_product)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product_one_right bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes)
open TwistThetaCommonMellinPolynomialGrid (origin_polynomial_row_at)
open TwistThetaCommonMellinPolynomialSlices (originPolynomialSlice)
open TwistThetaLeftMellinFineCells (thetaRadius powerPrecision subst_thetaRadius subst_powerPrecision)
open TwistThetaLeftMellinPolynomial (late_weighted_power_distance)
open TwistThetaLeftMellinPolynomialGrid (polynomialBody polynomialData subst_polynomialData)
open TwistThetaMellinAffinePower (affineRow centered subst_centered)
open TwistThetaMellinFrozenPower (cutoff logSample subst_cutoff)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaReciprocalOriginalRows (unitSample originalBody originalData original_at subst_originalData)
open TwistThetaTailIntegrand (theta_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def logsAt (a V E : PTm n) : Fm PTm n :=
  le (U logF (GaussianPositiveRationalLogarithm.data a V)) E

ipra_subst logsAt [subst_U, GaussianPositiveRationalLogarithm.subst_data]

def sliceLogs (A L V E : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶ logsAt (succ (Syn.shift A+var 0)) (Syn.shift V) (Syn.shift E))

ipra_subst sliceLogs [subst_logsAt, Syn.subst_shift, Syn.shift_subst]

private theorem row_distance (f : PTm 2) (i N prime A V k p x z Hpow w B M E r : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hB : Γ ⊢[PRAAx] le one B)
    (hk : Γ ⊢[PRAAx] le k one) (coef : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (disk : Γ ⊢[PRAAx] bounded (coefficient w B) M one)
    (logs : Γ ⊢[PRAAx] logsAt (succ (A+i)) V E)
    (late : Γ ⊢[PRAAx] le r (powerPrecision V Hpow)) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 (originalBody f) i (originalData N prime A V k p x z Hpow V w B))
      (rowValue (cutoff M E r)
        (inst2 (polynomialBody f) (A+i) (polynomialData N prime one V one k p x z M E r)) (centered w B))
      (num 5*thetaRadius V) (V*unit r) := by
  let b := succ (A+i)
  let θ := thetaSum f N (succ prime) b V k p x z
  let s := powerPrecision V Hpow
  let y := powerData w B b V
  let j := squarePrecision powerF s y
  let C := thetaRadius V
  let step := radiusPoint one V
  let weight := qmul step θ
  let phase := ap2 powerF j y
  have hb : Γ ⊢[PRAAx] le one b := Common.one_le_succ _
  have hbb := positive_product b b hb hb
  have θbound : Γ ⊢[PRAAx] bounded θ C one :=
    bounded_radius_mono _ _ _ _ _ hbb (le_refl one)
      (le_congr (.eqRefl _) (.eqRefl _) (mul_le_mul_left C hbb))
      (theta_bound f N (succ prime) b V k p x z hN hb hV hk coef)
  have weightBound : Γ ⊢[PRAAx] bounded weight C V :=
    bound_congr (.eqRefl _) (one_mul C) (.eqRefl V)
      (bounded_product_one_right hV (radius_bounded one V hV) θbound)
  have source : Γ ⊢[PRAAx] source w B b V := .andI hB (.andI hb hV)
  have clock : Γ ⊢[PRAAx] le r j := le_trans late (le_add_right _ _)
  have near := late_weighted_power_distance w B b V M E r j C V weight source clock disk logs hV weightBound
  have sample : Γ ⊢[PRAAx] unitSample f N prime (succ A+i) V k p x z s w B ≐
      unitSample f N prime b V k p x z s w B := by
    ipra_congr (unitSample f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) : PTm 11) with
      [.eqRefl _, .eqRefl _, succ_add A i, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _,
        .eqRefl _, .eqRefl _, .eqRefl _]
      using [TwistThetaReciprocalOriginalRows.subst_unitSample]
  have regroup : Γ ⊢[PRAAx] qmul weight phase ≐ unitSample f N prime b V k p x z s w B :=
    (qmul_associative step θ phase).eqTrans (qmul_congr (.eqRefl step) (qmul_commutative θ phase))
  have left := regroup.eqTrans ((original_at f i N prime A V k p x z Hpow V w B).eqTrans sample).eqSymm
  have stored := origin_polynomial_row_at (Γ := Γ) f (A+i) N prime V k p x z M E r
  have right : Γ ⊢[PRAAx] rowValue (cutoff M E r) (affineRow weight (logSample M E r b V)) (centered w B) ≐
      rowValue (cutoff M E r) (inst2 (polynomialBody f) (A+i)
        (polynomialData N prime one V one k p x z M E r)) (centered w B) := by
    ipra_congr (rowValue (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _, stored.eqSymm, .eqRefl _]
  exact distance_congr left right (.eqRefl _) (.eqRefl _) near

set_option maxHeartbeats 700000 in
/-- Compare the complete original native low-time slice with the same
rows of the stored strip polynomial. -/
theorem original_slice_polynomial_distance (f : PTm 2) (A L N prime V k p x z Hpow w B M E r : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hB : Γ ⊢[PRAAx] le one B)
    (hk : Γ ⊢[PRAAx] le k one) (coef : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (disk : Γ ⊢[PRAAx] bounded (coefficient w B) M one)
    (logs : Γ ⊢[PRAAx] sliceLogs A L V E)
    (late : Γ ⊢[PRAAx] le r (powerPrecision V Hpow)) (short : Γ ⊢[PRAAx] le L V) :
    Γ ⊢[PRAAx] distanceBounded
      (sum (originalBody f) L (originalData N prime A V k p x z Hpow V w B))
      (evaluate (originPolynomialSlice f A L N prime V k p x z M E r) (centered w B))
      (num 5*thetaRadius V) (unit r) := by
  let original := originalData N prime A V k p x z Hpow V w B
  let t := polynomialBody f
  let data := polynomialData N prime one V one k p x z M E r
  let cutoff := TwistThetaMellinFrozenPower.cutoff M E r
  let q := centered w B
  let y := valueData cutoff (pairT A data) q
  have hU := unit_positive (Γ := Γ) r
  have hDen := positive_product _ _ hV hU
  have all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶ distanceBounded
      (inst2 (originalBody f) (var 0) (Syn.shift original))
      (inst2 (valueBody (offB t)) (var 0) (Syn.shift y))
      (Syn.shift (num 5*thetaRadius V)) (Syn.shift (V*unit r))) := by
    ipra_enter [hi] with [hN, hV, hB, hk, coef, disk, logs, late]
      using [original, y, cutoff, data, q, subst_originalData, subst_valueData, subst_cutoff, subst_polynomialData,
        subst_centered, subst_unitAmplitudes, subst_sliceLogs, subst_thetaRadius, subst_powerPrecision, subst_coefficient]
    let sh (v : PTm n) := Syn.shift v
    let Δ := lt (var 0) (sh L) :: Γ.map Fm.shift
    let i : PTm (n+1) := var 0
    let c := TwistThetaMellinFrozenPower.cutoff (sh M) (sh E) (sh r)
    let d := polynomialData (sh N) (sh prime) one (sh V) one (sh k) (sh p) (sh x) (sh z) (sh M) (sh E) (sh r)
    let wp := centered (sh w) (sh B)
    have logRows : Δ ⊢[PRAAx] sliceLogs (sh A) (sh L) (sh V) (sh E) := logs
    have atI := logRows.allE i
    simp only [Fm.subst_imp, subst_lt, subst_logsAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
      PTm.subst_succ, PTm.subst_add] at atI
    have near := row_distance f i (sh N) (sh prime) (sh A) (sh V) (sh k) (sh p) (sh x) (sh z)
      (sh Hpow) (sh w) (sh B) (sh M) (sh E) (sh r) hN hV hB hk coef disk (atI.impE hi) late
    have rb : Δ ⊢[PRAAx] inst2 (valueBody (offB t)) i (valueData c (pairT (sh A) d) wp) ≐
        rowValue c (inst2 t (sh A+i) d) wp :=
      (value_at (offB t) c (pairT (sh A) d) wp i).eqTrans
        (by ipra_congr (rowValue (var 0) (var 1) (var 2) : PTm 3)
              with [.eqRefl c, inst2_offB_pair t i (sh A) d, .eqRefl wp])
    exact distance_congr (.eqRefl _) rb.eqSymm (.eqRefl _) (.eqRefl _) near
  have raw := QSumTactics.qsum_distance_bounded (originalBody f) (valueBody (offB t)) L original y
    (num 5*thetaRadius V) (V*unit r) hDen all
  have total := distance_radius_mono _ _ _ _ (num 5*thetaRadius V) (unit r) hDen hU
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (num 5*thetaRadius V*unit r) short)) raw
  exact distance_congr (.eqRefl _) (polynomial_fold_evaluation (offB t) cutoff L (pairT A data) q).eqSymm
    (.eqRefl _) (.eqRefl _) total

#print axioms original_slice_polynomial_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalOriginalPolynomial

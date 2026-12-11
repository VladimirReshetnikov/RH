import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCommonMellinPolynomialGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightNamedKernel
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Transpose the literal full Mellin powers at arbitrary strip queries.
Each coefficient column uses the original Gaussian and named time power. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMellinTransposition

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianAffineExponentialFold (rowValue valueFold value_at polynomial_fold_evaluation)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded)
open GaussianEulerIntegrandName (coefficient subst_coefficient)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (columnFirst column_sum_at)
open GaussianRationalHorner (evaluate qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TwistThetaCandidateReadback (primeCharacter subst_primeCharacter)
open TwistThetaCommonMellinPolynomialGrid (originPolynomial origin_polynomial_row_at)
open TwistThetaLeftMellinPolynomialGrid (polynomialBody polynomialData subst_polynomialData)
open TwistThetaMellinAffinePower (affineRow centered subst_centered weighted_power_distance)
open TwistThetaMellinFrozenPower (precision cutoff logSample)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum)
open TwistThetaRightMellinPolynomial (logCap log_at_le_cap)
open TwistThetaRightNamedKernel (namedQuadrature named_at)
open TwistThetaRightOriginGrid (originGrid cell cell_at)
open TwistThetaRightPhase (rawPhase subst_rawPhase gridData subst_gridData)
open TwistThetaRightTimeKernel (quadrature kernel_at column_factor)
open TwistThetaRightTransposition (timeFactor matrixBody coefficient_first)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def namedTimeRatio (i V r w B : PTm n) : PTm n :=
  qmul (radiusPoint V (succ i)) (rawPhase r (shifted w B) B (succ i) V)

ipra_subst namedTimeRatio [subst_rawPhase, subst_shifted]

/-- The column transposition accepts the phase after the time factor has
been divided out. This ratio recovers the full named power exactly. -/
def namedPhaseBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  namedTimeRatio (var 0) (sndT b) (fstT a) (sndT a) (fstT b)

def namedOrigin (f : PTm 2) (H N d V j p x z r w B : PTm n) : PTm n :=
  originGrid f namedPhaseBody H N d V j p x z (gridData r w B V)

private theorem named_ratio_at (i V r w B : PTm n) :
    Γ ⊢[PRAAx] inst2 namedPhaseBody i (gridData r w B V) ≐ namedTimeRatio i V r w B := by
  simp only [namedPhaseBody, inst2, subst_namedTimeRatio, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_pair_simp using [gridData]

theorem time_factor_at (i V r w B : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] timeFactor namedPhaseBody i V (gridData r w B V) ≐
      qmul (radiusPoint one V) (rawPhase r (shifted w B) B (succ i) V) := by
  let a := succ i
  let m := radiusPoint one V
  let x := radiusPoint a V
  let y := radiusPoint V a
  let u := rawPhase r (shifted w B) B a V
  have ha : Γ ⊢[PRAAx] le one a := Common.one_le_succ i
  have cancel : Γ ⊢[PRAAx] qmul (qmul m x) y ≐ m := by
    ipra_gauss_eq with [ha,hV] using [m,x,y,radiusPoint,radiusNumerator]
  exact (qmul_congr (.eqRefl (qmul m x)) (named_ratio_at i V r w B)).eqTrans
    ((qmul_associative (qmul m x) y u).eqSymm.eqTrans (qmul_congr cancel (.eqRefl u)))

theorem quadrature_at_column (H k V j p z r w B : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] quadrature namedPhaseBody H k V j p z (gridData r w B V) ≐
      namedQuadrature H k V j p z r w B := by
  unfold quadrature namedQuadrature
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_hi] with [hV] using [TwistThetaRightTimeKernel.subst_kernelData,
    TwistThetaRightNamedKernel.subst_namedData, subst_gridData, Syn.shift]
  ipra_scope i sh Δ
  have row := kernel_at (Γ := Δ) namedPhaseBody i (sh k) (sh V) (sh j) (sh p) (sh z)
    (gridData (sh r) (sh w) (sh B) (sh V))
  exact row.eqTrans ((qmul_congr (time_factor_at i (sh V) (sh r) (sh w) (sh B) hV) (.eqRefl _)).eqTrans
    (named_at i (sh k) (sh V) (sh j) (sh p) (sh z) (sh r) (sh w) (sh B)).eqSymm)

def coefficientFirst (f : PTm 2) (H N d V j p x z r w B : PTm n) : PTm n :=
  columnFirst (matrixBody f namedPhaseBody) H N (TwistThetaRightOriginGrid.gridData N d V j p x z (gridData r w B V))

theorem named_coefficient_first (f : PTm 2) (H N d V j p x z r w B : PTm n) :
    Γ ⊢[PRAAx] namedOrigin f H N d V j p x z r w B ≐ coefficientFirst f H N d V j p x z r w B :=
  coefficient_first f namedPhaseBody H N d V j p x z (gridData r w B V)

/-- Read each transposed column directly as the original coefficient
times its finite Mellin sum. No restriction to the right edge is needed. -/
theorem column_at (f : PTm 2) (i H N d V j p x z r w B : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalFubini.columnSumBody (matrixBody f namedPhaseBody)) i
      (pairT H (TwistThetaRightOriginGrid.gridData N d V j p x z (gridData r w B V))) ≐
      qmul (qmul (primeCharacter d (succ i)) (inst2 f i x)) (namedQuadrature H i V j p z r w B) := by
  exact (column_sum_at _ _ _ _).eqTrans ((column_factor f namedPhaseBody H N i d V j p x z _).eqTrans
    (qmul_congr (.eqRefl _) (quadrature_at_column H i V j p z r w B hV)))

theorem named_origin_cell (f : PTm 2) (i N d V j p x z r w B : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] cell f namedPhaseBody i N d V j p x z (gridData r w B V) ≐
      qmul (qmul (radiusPoint one V) (thetaSum f N d (succ i) V j p x z))
        (rawPhase r (shifted w B) B (succ i) V) := by
  let a := radiusPoint one V
  let b := radiusPoint (succ i) V
  let c := inst2 namedPhaseBody i (gridData r w B V)
  let v := thetaSum f N d (succ i) V j p x z
  let u := rawPhase r (shifted w B) B (succ i) V
  have regroup : Γ ⊢[PRAAx] qmul a (qmul (qmul v b) c) ≐ qmul (timeFactor namedPhaseBody i V (gridData r w B V)) v :=
    (qmul_congr (.eqRefl a) ((qmul_associative v b c).eqTrans (GaussianRationalPowerAlgebra.qmul_commutative v (qmul b c)))).eqTrans
      ((qmul_associative a (qmul b c) v).eqSymm.eqTrans (qmul_congr (qmul_associative a b c).eqSymm (.eqRefl v)))
  exact regroup.eqTrans ((qmul_congr (time_factor_at i V r w B hV) (.eqRefl v)).eqTrans
    ((qmul_associative a u v).eqTrans
      ((qmul_congr (.eqRefl a) (GaussianRationalPowerAlgebra.qmul_commutative u v)).eqTrans (qmul_associative a v u).eqSymm)))

/-- Compare the original named Mellin grid to the exact stored full
polynomial at a general centered query. The only error comes from
approximating the full time power by the affine Taylor row. -/
theorem named_origin_polynomial_distance (f : PTm 2) (H N prime V j p x z M L r w B C : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (disk : Γ ⊢[PRAAx] bounded (coefficient (shifted w B) B) M one)
    (logs : Γ ⊢[PRAAx] le (logCap H V) L)
    (caps : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
      bounded (thetaSum f (Syn.shift N) (succ (Syn.shift prime)) (succ (var 0)) (Syn.shift V)
        (Syn.shift j) (Syn.shift p) (Syn.shift x) (Syn.shift z)) (Syn.shift C) one)) :
    Γ ⊢[PRAAx] distanceBounded (namedOrigin f H N (succ prime) V j p x z (precision M r) w B)
      (evaluate (originPolynomial f H N prime V j p x z M L r) (centered (shifted w B) B))
      (H*(C*num 3)) (V*unit r) := by
  let a := cutoff M L r
  let d := polynomialData N prime one V one j p x z M L r
  let q := centered (shifted w B) B
  let table := polynomialBody f
  have hDen := positive_product V (unit r) hV (unit_positive r)
  have near : Γ ⊢[PRAAx] distanceBounded (namedOrigin f H N (succ prime) V j p x z (precision M r) w B)
      (valueFold table a H d q) (H*(C*num 3)) (V*unit r) := by
    ipra_qsum_dist [hi] with [hB, hV, disk, logs, caps, hDen]
      using [namedOrigin, originGrid, a, d, q, valueFold, Syn.shift]
    ipra_scope i sh Δ
    let A := cutoff (sh M) (sh L) (sh r)
    let Q := centered (shifted (sh w) (sh B)) (sh B)
    let D := polynomialData (sh N) (sh prime) one (sh V) one (sh j) (sh p) (sh x) (sh z)
      (sh M) (sh L) (sh r)
    let Y := gridData (precision (sh M) (sh r)) (sh w) (sh B) (sh V)
    let θ := thetaSum f (sh N) (succ (sh prime)) (succ i) (sh V) (sh j) (sh p) (sh x) (sh z)
    let weight := qmul (radiusPoint one (sh V)) θ
    ipra_specialize caps at i as cap with [hi] using [subst_thetaSum, Syn.subst_subst, Syn.up_succ]
    have rowCap : Δ ⊢[PRAAx] bounded weight (sh C) (sh V) :=
      bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
        (bounded_product_one_right hV (radius_bounded one (sh V) hV) cap)
    have close := weighted_power_distance (shifted (sh w) (sh B)) (sh B) (succ i) (sh V) (sh M) (sh L)
      (sh r) (sh C) (sh V) weight (.andI hB (.andI (Common.one_le_succ i) hV)) disk
      (le_trans (log_at_le_cap (sh H) (sh V) i hi) logs) hV rowCap
    have point := (cell_at (Γ := Δ) f namedPhaseBody i (sh N) (succ (sh prime)) (sh V) (sh j) (sh p)
      (sh x) (sh z) Y).eqTrans
        (named_origin_cell f i (sh N) (succ (sh prime)) (sh V) (sh j) (sh p) (sh x) (sh z)
          (precision (sh M) (sh r)) (sh w) (sh B) hV)
    have row := origin_polynomial_row_at (Γ := Δ) f i (sh N) (sh prime) (sh V) (sh j) (sh p)
      (sh x) (sh z) (sh M) (sh L) (sh r)
    have value := (value_at (Γ := Δ) table A D Q i).eqTrans
      (by ipra_congr (rowValue (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl A, row, .eqRefl Q])
    exact distance_congr point.eqSymm value.eqSymm (.eqRefl _) (.eqRefl _) close
  exact distance_congr (.eqRefl _) (polynomial_fold_evaluation table a H d q).eqSymm (.eqRefl _) (.eqRefl _) near

#print axioms named_coefficient_first
#print axioms column_at
#print axioms named_origin_polynomial_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMellinTransposition

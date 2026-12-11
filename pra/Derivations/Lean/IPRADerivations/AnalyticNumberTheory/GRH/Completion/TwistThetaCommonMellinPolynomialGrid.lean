import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCommonMellinPolynomialRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinPolynomialGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightMellinPolynomial
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! The full native right grid uses the same uncontracted row program as
the left detector polynomial, with the full positive time index range. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCommonMellinPolynomialGrid

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianAffineExponentialFold (polynomialFold valueBody valueData value_at polynomial_fold_evaluation)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEulerIntegrandName (coefficient)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (evaluate qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaCommonMellinPolynomialRow (right_origin_row_distance)
open TwistThetaLeftMellinPolynomialGrid (polynomialBody polynomialData polynomialRow polynomial_row_at subst_polynomialData)
open TwistThetaMellinAffinePower (affineRow centered subst_centered)
open TwistThetaMellinFrozenPower (cutoff logSample subst_cutoff)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum)
open TwistThetaRightMellinPolynomial (logCap log_at_le_cap subst_logCap)
open TwistThetaRightOriginGrid (originGrid gridBody cell_at)
open TwistThetaRightPhase (gridPhase gridData subst_gridData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def originPolynomial (f : PTm 2) (H N prime V j p x z M L r : PTm n) : PTm n :=
  polynomialFold (polynomialBody f) (cutoff M L r) H (polynomialData N prime one V one j p x z M L r)

/-- On the full origin grid, the common row program uses numerator
succ i and denominator V. The selected detector range will use the
corresponding consecutive rows by its proved origin address. -/
theorem origin_polynomial_row_at (f : PTm 2) (i N prime V j p x z M L r : PTm n) :
    Γ ⊢[PRAAx] inst2 (polynomialBody f) i (polynomialData N prime one V one j p x z M L r) ≐
      affineRow (qmul (radiusPoint one V) (thetaSum f N (succ prime) (succ i) V j p x z))
        (logSample M L r (succ i) V) := by
  have time : Γ ⊢[PRAAx] one*one+i ≐ succ i := by ipra_ring
  have den : Γ ⊢[PRAAx] (V*one)*one ≐ V := (Common.mul_one_right _).eqTrans (Common.mul_one_right _)
  have theta : Γ ⊢[PRAAx] thetaSum f N (succ prime) (one*one+i) ((V*one)*one) j p x z ≐
      thetaSum f N (succ prime) (succ i) V j p x z := by
    ipra_congr (thetaSum f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl N, .eqRefl (succ prime), time, den, .eqRefl j, .eqRefl p, .eqRefl x, .eqRefl z]
  have log : Γ ⊢[PRAAx] logSample M L r (one*one+i) ((V*one)*one) ≐ logSample M L r (succ i) V := by
    ipra_congr (logSample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl M, .eqRefl L, .eqRefl r, time, den]
  refine (polynomial_row_at f i N prime one V one j p x z M L r).eqTrans ?_
  change Γ ⊢[PRAAx] affineRow
    (qmul (radiusPoint one ((V*one)*one)) (thetaSum f N (succ prime) (one*one+i) ((V*one)*one) j p x z))
    (logSample M L r (one*one+i) ((V*one)*one)) ≐ _
  ipra_congr (affineRow (var 0) (var 1) : PTm 2)
    with [qmul_congr (radius_congr (.eqRefl one) den) theta, log]

/-- The full right origin sum is approximated by the common Taylor
polynomial with radius TC(7+10T)/2^r, using any uniform original theta
sample cap C on this same time grid. -/
theorem origin_polynomial_distance (f : PTm 2) (H N prime V j p x z q w B M L r T C : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (rightLine : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (disk : Γ ⊢[PRAAx] bounded (coefficient (shifted w B) B) M one)
    (logs : Γ ⊢[PRAAx] le (logCap H V) L) (late : Γ ⊢[PRAAx] le r q) (room : Γ ⊢[PRAAx] le H (T*V))
    (caps : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
      bounded (thetaSum f (Syn.shift N) (succ (Syn.shift prime)) (succ (var 0)) (Syn.shift V)
        (Syn.shift j) (Syn.shift p) (Syn.shift x) (Syn.shift z)) (Syn.shift C) one)) :
    Γ ⊢[PRAAx] distanceBounded (originGrid f gridPhase H N (succ prime) V j p x z (gridData q w B V))
      (evaluate (originPolynomial f H N prime V j p x z M L r) (centered (shifted w B) B))
      (T*(num 7+num 10*T)*C) (unit r) := by
  let Bnd := (num 7+num 10*T)*C
  let rightData := gridData q w B V
  let s := TwistThetaRightOriginGrid.gridData N (succ prime) V j p x z rightData
  let d := polynomialData N prime one V one j p x z M L r
  let h := cutoff M L r
  let point := centered (shifted w B) B
  let table := polynomialBody f
  have hu := unit_positive (Γ := Γ) r
  have den := positive_product _ _ hV hu
  have rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶ distanceBounded
      (inst2 (gridBody f gridPhase) (var 0) (Syn.shift s))
      (inst2 (valueBody table) (var 0) (Syn.shift (valueData h d point)))
      (Syn.shift Bnd) (Syn.shift (V*unit r))) := by
    ipra_enter [hi] with [hB, hV, rightLine, disk, logs, late, room, caps]
      using [Bnd, s, d, h, point, rightData, subst_gridData, TwistThetaRightOriginGrid.subst_gridData,
        subst_polynomialData, subst_cutoff, subst_centered, subst_logCap, GaussianEulerIntegrandName.subst_coefficient,
        GaussianGammaEulerHeadShift.subst_shifted, GaussianAffineExponentialFold.subst_valueData]
    ipra_scope i sh Δ
    let h' := cutoff (sh M) (sh L) (sh r)
    let d' := polynomialData (sh N) (sh prime) one (sh V) one (sh j) (sh p) (sh x) (sh z) (sh M) (sh L) (sh r)
    let u := centered (shifted (sh w) (sh B)) (sh B)
    let y := gridData (sh q) (sh w) (sh B) (sh V)
    ipra_specialize caps at i as cap with [hi] using [subst_thetaSum, Syn.subst_subst, Syn.up_succ]
    have here := right_origin_row_distance f i (sh N) (succ (sh prime)) (sh V) (sh j) (sh p) (sh x) (sh z)
      (sh q) (sh w) (sh B) (sh M) (sh L) (sh r) (sh C) (sh T) hB hV rightLine disk
      (le_trans (log_at_le_cap (sh H) (sh V) i hi) logs) late (le_trans hi room) cap
    have read := (value_at (Γ := Δ) table h' d' u i).eqTrans
      (by ipra_congr (GaussianAffineExponentialFold.rowValue (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl h', origin_polynomial_row_at f i (sh N) (sh prime) (sh V) (sh j) (sh p) (sh x)
            (sh z) (sh M) (sh L) (sh r), .eqRefl u])
    exact distance_congr (cell_at f gridPhase i (sh N) (succ (sh prime)) (sh V) (sh j) (sh p)
      (sh x) (sh z) y).eqSymm read.eqSymm (.eqRefl _) (.eqRefl _) here
  have total := QSumTactics.qsum_distance_bounded _ _ _ _ _ Bnd (V*unit r) den rows
  have pay : Γ ⊢[PRAAx] le ((H*Bnd)*unit r) ((T*(num 7+num 10*T)*C)*(V*unit r)) :=
    le_congr (by ipra_ring) (by dsimp only [Bnd]; ipra_ring) (mul_le_mul_right (Bnd*unit r) room)
  exact distance_congr (.eqRefl _) (polynomial_fold_evaluation table h H d point).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ den hu pay total)

#print axioms origin_polynomial_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCommonMellinPolynomialGrid

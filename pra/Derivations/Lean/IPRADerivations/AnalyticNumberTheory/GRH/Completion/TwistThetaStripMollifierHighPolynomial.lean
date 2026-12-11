import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCommonMellinPolynomialSlices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierShift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTailIntegrand
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.BinderTactics

/-! The stored Taylor polynomial uses the same original high-time rows
throughout the strip, including the literal row at time one. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierHighPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re subst_re)
open GaussianAffineExponentialFold (rowValue value_at valueBody valueData polynomial_fold_evaluation subst_valueData)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianEulerIntegrandName (coefficient subst_coefficient)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes)
open TwistThetaCommonMellinPolynomialGrid (origin_polynomial_row_at)
open TwistThetaCommonMellinPolynomialRow (origin_row_distance_of_weight)
open TwistThetaCommonMellinPolynomialSlices (originPolynomialSlice)
open TwistThetaLeftMellinPolynomialGrid (polynomialBody polynomialData subst_polynomialData)
open TwistThetaMellinAffinePower (centered subst_centered)
open TwistThetaMellinFrozenPower (cutoff subst_cutoff)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaRightMellinPolynomial (logCap log_at_le_cap subst_logCap)
open TwistThetaRightMollifierCut (mollifierGrid)
open TwistThetaRightOriginGrid (gridBody cell_at)
open TwistThetaRightPhase (gridPhase gridData subst_gridData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Compare the original high phase grid directly to the corresponding
consecutive rows of the shared stored Taylor polynomial. -/
theorem high_polynomial_distance (f : PTm 2) (start count N prime V j p x z q w W B M L r T : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (amp : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (hW : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w W B)
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B))
    (disk : Γ ⊢[PRAAx] bounded (coefficient (shifted w B) B) M one)
    (logs : Γ ⊢[PRAAx] le (logCap (start+count) V) L) (late : Γ ⊢[PRAAx] le r q)
    (begins : Γ ⊢[PRAAx] le V (succ start)) (room : Γ ⊢[PRAAx] le (start+count) (T*V)) :
    Γ ⊢[PRAAx] distanceBounded (mollifierGrid f gridPhase start count N (succ prime) V j p x z (gridData q w B V))
      (evaluate (originPolynomialSlice f start count N prime V j p x z M L r) (centered (shifted w B) B))
      (count*((num 7+num 10*T)*two)) (V*unit r) := by
  let table := polynomialBody f
  let d := polynomialData N prime one V one j p x z M L r
  let D := cutoff M L r
  let point := centered (shifted w B) B
  let phaseData := gridData q w B V
  let y := TwistThetaRightOriginGrid.gridData N (succ prime) V j p x z phaseData
  let A := (num 7+num 10*T)*two
  let E := V*unit r
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ hV (unit_positive r)
  have folded := polynomial_fold_evaluation (Γ := Γ) (offB table) D count (pairT start d) point
  have rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift count) ⟶ distanceBounded
      (inst2 (offB (gridBody f gridPhase)) (var 0) (Syn.shift (pairT start y)))
      (inst2 (valueBody (offB table)) (var 0) (Syn.shift (valueData D (pairT start d) point)))
      (Syn.shift A) (Syn.shift E)) := by
    ipra_enter [hi] with [hN,hV,hj,amp,hW,right,disk,logs,late,begins,room]
      using [A,E,D,d,point,y,phaseData,subst_polynomialData,subst_cutoff,subst_centered,subst_valueData,
        subst_gridData,TwistThetaRightOriginGrid.subst_gridData,subst_coefficient,subst_shifted,
        subst_logCap,subst_unit,subst_unitAmplitudes,subst_re,GaussianEulerUpperPowerCoefficients.subst_source]
    ipra_scope i sh Δ shifting [start,count,N,prime,V,j,p,x,z,q,w,W,B,M,L,r,T]
    let index := start'+i
    let data := polynomialData N' prime' one V' one j' p' x' z' M' L' r'
    let k := cutoff M' L' r'
    let value := centered (shifted w' B') B'
    let a := succ index
    let phase := gridData q' w' B' V'
    have inRange : Δ ⊢[PRAAx] lt index (start'+count') :=
      le_congr (add_succ start' i) (.eqRefl _) (add_le_add_left start' hi)
    have beginsAt : Δ ⊢[PRAAx] le V' a :=
      le_trans begins (le_congr (.eqRefl _) (succ_add start' i) (le_add_right (succ start') i))
    have hA : Δ ⊢[PRAAx] le one a := Common.one_le_succ index
    have source : Δ ⊢[PRAAx] GaussianEulerIntegrandName.source w' B' a V' := .andI hW.andE₁ (.andI hA hV)
    have shiftedWeight := TwistThetaStripMollifierShift.shifted_power_observation q' w' W' B' a V' hW source right beginsAt
    have theta := TwistThetaTailIntegrand.theta_bound f N' (succ prime') a V' j' p' x' z' hN hA hV hj amp
    have timeSq := LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono beginsAt beginsAt
    have cap : Δ ⊢[PRAAx] bounded (thetaSum f N' (succ prime') a V' j' p' x' z') two one := by
      ipra_radius_mono theta with [hA,timeSq]
    have here := origin_row_distance_of_weight f index N' (succ prime') V' j' p' x' z' q' w' B' M' L' r' two T'
      hW.andE₁ hV shiftedWeight disk (le_trans (log_at_le_cap (start'+count') V' index inRange) logs) late
      (le_trans inRange room) cap
    have row := (inst2_offB_pair (Γ := Δ) table i start' data).eqTrans
      (origin_polynomial_row_at f index N' prime' V' j' p' x' z' M' L' r')
    have scalar := (value_at (Γ := Δ) (offB table) k (pairT start' data) value i).eqTrans
      (by ipra_congr (rowValue (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl k, row, .eqRefl value])
    have left := (inst2_offB_pair (Γ := Δ) (gridBody f gridPhase) i start'
      (TwistThetaRightOriginGrid.gridData N' (succ prime') V' j' p' x' z' phase)).eqTrans
      (cell_at f gridPhase index N' (succ prime') V' j' p' x' z' phase)
    exact distance_congr left.eqSymm scalar.eqSymm (.eqRefl _) (.eqRefl _) here
  exact distance_congr (.eqRefl _) folded.eqSymm (.eqRefl _) (.eqRefl _)
    (QSumTactics.qsum_distance_bounded _ _ _ _ _ A E hE rows)

#print axioms high_polynomial_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierHighPolynomial

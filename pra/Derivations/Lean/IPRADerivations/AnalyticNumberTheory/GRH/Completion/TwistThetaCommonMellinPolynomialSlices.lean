import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCommonMellinPolynomialGrid
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-! Split the single origin polynomial into consecutive time portions.
Its compact portion is exactly the existing detector polynomial. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCommonMellinPolynomialSlices

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianAffineExponentialFold (polynomialFold rowValue value_at valueBody valueData valueFold
  polynomial_fold_evaluation subst_valueData)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate qadd qmul positive_product)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open TwistThetaCommonMellinPolynomialGrid (originPolynomial origin_polynomial_row_at)
open TwistThetaDetectorGrid (panelCount subst_panelCount)
open TwistThetaLeftMellinPolynomialGrid (gridPolynomial polynomialBody polynomialData polynomialRow polynomial_row_at
  subst_polynomialData)
open TwistThetaMellinAffinePower (affineRow)
open TwistThetaMellinFrozenPower (cutoff logSample subst_cutoff)
open TwistThetaOriginalTruncation (thetaSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def originPolynomialSlice (f : PTm 2) (start count N prime V j p x z M L r : PTm n) : PTm n :=
  polynomialFold (offB (polynomialBody f)) (cutoff M L r) count
    (pairT start (polynomialData N prime one V one j p x z M L r))

ipra_subst originPolynomialSlice [GaussianAffineExponentialFold.subst_polynomialFold, subst_cutoff, subst_polynomialData]

private theorem offset_value_at (f : PTm 2) (D start x z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (valueBody (offB f)) i (valueData D (pairT start x) z) ≐
      inst2 (offB (valueBody f)) i (pairT start (valueData D x z)) := by
  have row := inst2_offB_pair (Γ := Γ) f i start x
  have cell : Γ ⊢[PRAAx] rowValue D (inst2 (offB f) i (pairT start x)) z ≐
      rowValue D (inst2 f (start+i) x) z := by
    ipra_congr (rowValue (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl D, row, .eqRefl z]
  exact (value_at (offB f) D (pairT start x) z i).eqTrans
    (cell.eqTrans ((value_at f D x z (start+i)).eqSymm.eqTrans (inst2_offB_pair (valueBody f) i start _).eqSymm))

private theorem slice_evaluation (f : PTm 2) (D start count x z : PTm n) :
    Γ ⊢[PRAAx] evaluate (polynomialFold (offB f) D count (pairT start x)) z ≐
      sum (offB (valueBody f)) count (pairT start (valueData D x z)) := by
  refine (polynomial_fold_evaluation (offB f) D count (pairT start x) z).eqTrans ?_
  change Γ ⊢[PRAAx] sum (valueBody (offB f)) count (valueData D (pairT start x) z) ≐ _
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_hi] using [subst_valueData]
  exact offset_value_at f (Syn.shift D) (Syn.shift start) (Syn.shift x) (Syn.shift z) (var 0)

/-- Split an already selected consecutive polynomial slice at a second time
address while preserving all observation clocks and polynomial coefficients. -/
theorem origin_polynomial_slice_split (f : PTm 2) (start count tail N prime V j p x z M L r point : PTm n) :
    Γ ⊢[PRAAx] evaluate (originPolynomialSlice f start (count+tail) N prime V j p x z M L r) point ≐
      qadd (evaluate (originPolynomialSlice f start count N prime V j p x z M L r) point)
        (evaluate (originPolynomialSlice f (start+count) tail N prime V j p x z M L r) point) := by
  let table := polynomialBody f
  let data := polynomialData N prime one V one j p x z M L r
  let k := cutoff M L r
  let t := valueBody table
  let y := valueData k data point
  have whole := slice_evaluation (Γ := Γ) table k start (count+tail) data point
  have cut := GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) (offB t) count tail (pairT start y)
  have head := slice_evaluation (Γ := Γ) table k start count data point
  have last := slice_evaluation (Γ := Γ) table k (start+count) tail data point
  have tailRead : Γ ⊢[PRAAx] sum (offB (offB t)) tail (pairT count (pairT start y)) ≐
      sum (offB t) tail (pairT (start+count) y) := by
    apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [_hi] using [y,k,data,subst_polynomialData,subst_cutoff,subst_valueData]
    let S := Syn.shift start
    let C := Syn.shift count
    let sh (u : PTm n) := Syn.shift u
    let d := polynomialData (sh N) (sh prime) one (sh V) one (sh j) (sh p) (sh x) (sh z) (sh M) (sh L) (sh r)
    let v := valueData (cutoff (sh M) (sh L) (sh r)) d (sh point)
    have index : (lt (var 0) (Syn.shift tail) :: Γ.map Fm.shift) ⊢[PRAAx] S+(C+var 0) ≐ (S+C)+var 0 := by ipra_ring
    have same : (lt (var 0) (Syn.shift tail) :: Γ.map Fm.shift) ⊢[PRAAx]
        inst2 t (S+(C+var 0)) v ≐ inst2 t ((S+C)+var 0) v := by
      ipra_congr (inst2 t (var 0) (var 1) : PTm 2) with [index, .eqRefl v]
    simpa only [S,C,v,d,sh,Syn.shift] using
      (inst2_offB_pair (offB t) (var 0) C (pairT S v)).eqTrans ((inst2_offB_pair t (C+var 0) S v).eqTrans
        (same.eqTrans (inst2_offB_pair t (var 0) (S+C) v).eqSymm))
  exact whole.eqTrans (cut.eqTrans (qadd_congr head.eqSymm (tailRead.eqTrans last.eqSymm)))

theorem origin_polynomial_split (f : PTm 2) (start count N prime V j p x z M L r point : PTm n) :
    Γ ⊢[PRAAx] evaluate (originPolynomial f (start+count) N prime V j p x z M L r) point ≐
      qadd (evaluate (originPolynomial f start N prime V j p x z M L r) point)
        (evaluate (originPolynomialSlice f start count N prime V j p x z M L r) point) := by
  let table := polynomialBody f
  let d := polynomialData N prime one V one j p x z M L r
  let k := cutoff M L r
  let v := valueData k d point
  have full := polynomial_fold_evaluation (Γ := Γ) table k (start+count) d point
  have cut := GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) (valueBody table) start count v
  have readHead := polynomial_fold_evaluation (Γ := Γ) table k start d point
  have readTail := slice_evaluation (Γ := Γ) table k start count d point
  exact full.eqTrans (cut.eqTrans (qadd_congr readHead.eqSymm readTail.eqSymm))

/-- The completed polynomial reads as the sum of the head, compact
portion, and tail at every query, with one common table and cutoff. -/
theorem origin_polynomial_decomposition (f : PTm 2) (start count tail N prime V j p x z M L r point : PTm n) :
    Γ ⊢[PRAAx] evaluate (originPolynomial f ((start+count)+tail) N prime V j p x z M L r) point ≐
      qadd (qadd (evaluate (originPolynomial f start N prime V j p x z M L r) point)
        (evaluate (originPolynomialSlice f start count N prime V j p x z M L r) point))
        (evaluate (originPolynomialSlice f (start+count) tail N prime V j p x z M L r) point) :=
  (origin_polynomial_split f (start+count) tail N prime V j p x z M L r point).eqTrans
    (qadd_congr (origin_polynomial_split f start count N prime V j p x z M L r point) (.eqRefl _))

theorem compact_row_matches_origin (f : PTm 2) (i N prime K T R j p x z M L r : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hR : Γ ⊢[PRAAx] le one R) :
    let V := (T*K)*R
    let start := pred (K*R)
    Γ ⊢[PRAAx] inst2 (polynomialBody f) (start+i) (polynomialData N prime one V one j p x z M L r) ≐
      inst2 (polynomialBody f) i (polynomialData N prime K T R j p x z M L r) := by
  intro V start
  let a := K*R+i
  have hStart : Γ ⊢[PRAAx] K*R ≐ succ start := Common.pos_of_one_le (positive_product _ _ hK hR)
  have time : Γ ⊢[PRAAx] succ (start+i) ≐ a :=
    (succ_add start i).eqSymm.eqTrans (congrAdd hStart.eqSymm (.eqRefl _))
  have theta : Γ ⊢[PRAAx] thetaSum f N (succ prime) (succ (start+i)) V j p x z ≐
      thetaSum f N (succ prime) a V j p x z := by
    ipra_congr (thetaSum f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl N, .eqRefl (succ prime), time, .eqRefl V, .eqRefl j, .eqRefl p, .eqRefl x, .eqRefl z]
  have log : Γ ⊢[PRAAx] logSample M L r (succ (start+i)) V ≐ logSample M L r a V := by
    ipra_congr (logSample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl M, .eqRefl L, .eqRefl r, time, .eqRefl V]
  have read : Γ ⊢[PRAAx] affineRow (qmul (radiusPoint one V) (thetaSum f N (succ prime) (succ (start+i)) V j p x z))
      (logSample M L r (succ (start+i)) V) ≐ polynomialRow f i N prime K T R j p x z M L r := by
    change Γ ⊢[PRAAx] _ ≐ affineRow (qmul (radiusPoint one V) (thetaSum f N (succ prime) a V j p x z))
      (logSample M L r a V)
    ipra_congr (affineRow (var 0) (var 1) : PTm 2) with [qmul_congr (.eqRefl (radiusPoint one V)) theta, log]
  exact (origin_polynomial_row_at f (start+i) N prime V j p x z M L r).eqTrans
    (read.eqTrans (polynomial_row_at f i N prime K T R j p x z M L r).eqSymm)

/-- On the shared mesh any initial segment of compact detector rows is the
same consecutive segment of the stored origin polynomial. -/
theorem compact_prefix_slice_evaluation (f : PTm 2) (count N prime K T R j p x z M L r point : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hR : Γ ⊢[PRAAx] le one R) :
    let V := (T*K)*R
    let start := pred (K*R)
    Γ ⊢[PRAAx] evaluate (originPolynomialSlice f start count N prime V j p x z M L r) point ≐
      evaluate (polynomialFold (polynomialBody f) (cutoff M L r) count (polynomialData N prime K T R j p x z M L r)) point := by
  intro V start
  let table := polynomialBody f
  let d := polynomialData N prime one V one j p x z M L r
  let e := polynomialData N prime K T R j p x z M L r
  let k := cutoff M L r
  refine (polynomial_fold_evaluation (offB table) k count (pairT start d) point).eqTrans
    (Prf.eqTrans ?_ (polynomial_fold_evaluation table k count e point).eqSymm)
  change Γ ⊢[PRAAx] sum (valueBody (offB table)) count (valueData k (pairT start d) point) ≐
    sum (valueBody table) count (valueData k e point)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_hi] with [hK, hR] using [V, start, d, e, k, subst_polynomialData,
    subst_cutoff, subst_valueData]
  let sh (a : PTm n) := Syn.shift a
  let Δ := lt (var 0) (sh count) :: Γ.map Fm.shift
  let V' := (sh T*sh K)*sh R
  let start' := pred (sh K*sh R)
  let d' := polynomialData (sh N) (sh prime) one V' one (sh j) (sh p) (sh x) (sh z) (sh M) (sh L) (sh r)
  let e' := polynomialData (sh N) (sh prime) (sh K) (sh T) (sh R) (sh j) (sh p) (sh x) (sh z) (sh M) (sh L) (sh r)
  let D := cutoff (sh M) (sh L) (sh r)
  have left := value_at (Γ := Δ) (offB table) D (pairT start' d') (sh point) (var 0)
  have row : Δ ⊢[PRAAx] inst2 (offB table) (var 0) (pairT start' d') ≐ inst2 table (var 0) e' :=
    (inst2_offB_pair table (var 0) start' d').eqTrans
      (compact_row_matches_origin f (var 0) (sh N) (sh prime) (sh K) (sh T) (sh R) (sh j) (sh p) (sh x) (sh z)
      (sh M) (sh L) (sh r) hK hR)
  have same : Δ ⊢[PRAAx] rowValue D (inst2 (offB table) (var 0) (pairT start' d')) (sh point) ≐
      rowValue D (inst2 table (var 0) e') (sh point) := by
    ipra_congr (rowValue (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl D, row, .eqRefl (sh point)]
  exact left.eqTrans (same.eqTrans (value_at table D e' (sh point) (var 0)).eqSymm)

/-- On the shared time mesh the compact polynomial already bounded by
the detector is exactly the corresponding slice of the full origin
polynomial, with a common Taylor degree and log observation. -/
theorem compact_slice_evaluation (f : PTm 2) (N prime K T R j p x z M L r point : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hR : Γ ⊢[PRAAx] le one R) :
    let V := (T*K)*R
    let start := pred (K*R)
    let count := R*panelCount K T
    Γ ⊢[PRAAx] evaluate (originPolynomialSlice f start count N prime V j p x z M L r) point ≐
      evaluate (gridPolynomial f N prime K T R j p x z M L r) point :=
  compact_prefix_slice_evaluation f (R*panelCount K T) N prime K T R j p x z M L r point hK hR

#print axioms origin_polynomial_slice_split
#print axioms compact_prefix_slice_evaluation
#print axioms origin_polynomial_decomposition
#print axioms compact_slice_evaluation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCommonMellinPolynomialSlices

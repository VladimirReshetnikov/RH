import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.RetainedValuationLogarithm
import IPRADerivations.Core.SumLemmas

/-! The finite sampled Euler convolution at a varying rational real part. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerCoefficient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorCases (divisor_orE)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' dvd_le')
open GaussianRationalHorner (qmul qzero positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalReciprocal (bounded_product_one)
open GaussianRootSchedule (binaryLength binary_length_correct)
open ComplexPhase (logSample)
open StandardGaussianFiniteFolds (naturalPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_symmetric)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ChangedLevelPrimeFactor (primeSample subst_primeSample sampleCost subst_sampleCost rowClock subst_rowClock)
open GeneratedExponentTables (count subst_count)
open RetainedEulerWeightedProduct (dirichlet_product logWeight)
open RetainedPrimePowerConvolution (divisorBit divisorLog subst_divisorLog divisor_log_zero divisor_log_bound
  divisorLogSum logData subst_logData log_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original finite coefficient of the convolution at divisor `d`. -/
def convRow (q ordinal c l K p a b tpos tneg den m d : PTm n) : PTm n :=
  qmul (divisorLog l m d)
    (qmul (primeSample q ordinal c K p d a b tpos tneg den)
      (primeSample q ordinal c K p (quo m d) a b tpos tneg den))

ipra_subst convRow [subst_divisorLog,subst_primeSample,subst_ap2]

/-- The retained prime-power term at the same rational coordinate as the
unweighted Dirichlet row. The logarithm uses the actual sampled prime base. -/
def eulerTerm (q ordinal c l K p a b tpos tneg den d : PTm n) : PTm n :=
  qmul (logWeight l d) (primeSample q ordinal c K p d a b tpos tneg den)

ipra_subst eulerTerm [RetainedEulerWeightedProduct.subst_logWeight,subst_primeSample]

theorem conv_row_as_euler_product (q ordinal c l K p a b tpos tneg den m d : PTm n) :
    Γ ⊢[PRAAx] convRow q ordinal c l K p a b tpos tneg den m d ≐
      qmul (naturalPoint (divisorBit m d))
        (qmul (eulerTerm q ordinal c l K p a b tpos tneg den d)
          (primeSample q ordinal c K p (quo m d) a b tpos tneg den)) := by
  let D := naturalPoint (divisorBit m d)
  let L := logWeight l d
  let A := primeSample q ordinal c K p d a b tpos tneg den
  let B := primeSample q ordinal c K p (quo m d) a b tpos tneg den
  exact (qmul_associative D L (qmul A B)).eqTrans
    (qmul_congr (.eqRefl _) (qmul_associative L A B).eqSymm)

/-- Retain the exact divisor clocks before sharing the product at `m`. -/
def clocks (m K p a b tpos tneg den : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift m)) ⟶
    le (rowClock (Syn.shift p) (var 0) (quo (Syn.shift m) (var 0)) (Syn.shift a) (Syn.shift b)
      (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den)) (Syn.shift K))

ipra_subst clocks [Syn.subst_shift,Syn.shift_subst,subst_rowClock,subst_ap2]

theorem clock_at (m K p a b tpos tneg den d : PTm n)
    (hs : Γ ⊢[PRAAx] clocks m K p a b tpos tneg den) (hd : Γ ⊢[PRAAx] lt d (succ m)) :
    Γ ⊢[PRAAx] le (rowClock p d (quo m d) a b tpos tneg den) K := by
  have atD : Γ ⊢[PRAAx] lt d (succ m) ⟶ le (rowClock p d (quo m d) a b tpos tneg den) K := by
    simpa only [clocks,Fm.subst_imp,subst_lt,subst_le,subst_rowClock,subst_ap2,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift] using hs.allE d
  exact .impE atD hd

private theorem conv_row_estimate (q ordinal c l K p a b tpos tneg den m d B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] clocks m K p a b tpos tneg den)
    (hd : Γ ⊢[PRAAx] lt d (succ m)) (hB : Γ ⊢[PRAAx] le m (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (convRow q ordinal c l K p a b tpos tneg den m d)
      (qmul (primeSample q ordinal c K p m a b tpos tneg den) (divisorLog l m d))
      (B*sampleCost) (unit p) := by
  let A (N : PTm n) := primeSample q ordinal c K p N a b tpos tneg den
  let w := divisorLog l m d
  have hu := unit_positive (Γ := Γ) p
  refine divisor_orE (d := d) (N := m) ?_ ?_
  · let Δ := (divisorBit m d ≐ zero) :: Γ
    have wZero := divisor_log_zero (Γ := Δ) l m d Prf.hyp0
    have left := (qmul_congr wZero (.eqRefl (qmul (A d) (A (quo m d))))).eqTrans (qmul_zero_left _)
    have right := (qmul_commutative (A m) w).eqTrans
      ((qmul_congr wZero (.eqRefl (A m))).eqTrans (qmul_zero_left _))
    exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hu.wk (zero_le _) (distance_refl_zero qzero (unit p) hu.wk))
  · let Δ := (rem m d ≐ zero) :: (d ≐ succ (pred d)) :: Γ
    have hd1 : Δ ⊢[PRAAx] le one d := Common.one_le_of_pos Prf.hyp1
    have hdle : Δ ⊢[PRAAx] le d m := dvd_le' Prf.hyp1 Prf.hyp0 (Common.pos_of_one_le hm.wk.wk)
    have hquo : Δ ⊢[PRAAx] le one (quo m d) := AnalyticNumberTheory.BlockCross.one_le_quo hd1 hdle
    have exactProduct : Δ ⊢[PRAAx] m ≐ d*quo m d := eq_of_dvd' Prf.hyp1 Prf.hyp0
    have comp := dirichlet_product q ordinal c K p d (quo m d) a b tpos tneg den
      (Common.pos_of_one_le hq.wk.wk) hi.wk.wk hd1 hquo hb.wk.wk hD.wk.wk hc.wk.wk
      (clock_at m K p a b tpos tneg den d hK.wk.wk hd.wk.wk)
    have right : Δ ⊢[PRAAx] A (d*quo m d) ≐ A m := by
      ipra_congr (primeSample (var 0) (var 1) (var 2) (var 3) (var 4)
          (var 5) (var 6) (var 7) (var 8) (var 9) (var 10) : PTm 11)
        with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,exactProduct.eqSymm,
          .eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]
    have wCap := divisor_log_bound l m d B (le_trans hdle hB.wk.wk)
    exact distance_congr (.eqRefl _) ((qmul_congr (.eqRefl w) right).eqTrans (qmul_commutative w (A m)))
      (.eqRefl _) (.eqRefl _) (distance_mul_left_one hu.wk.wk wCap comp)

def data (q ordinal c l K p a b tpos tneg den m : PTm n) : PTm n :=
  pack ![q,ordinal,c,l,K,p,a,b,tpos,tneg,den,m]

private def field (j : Fin 12) (x : PTm n) : PTm n := at1 (projections 12 j) x

private theorem subst_field {r : ℕ} (j : Fin 12) (σ : Fin n → PTm r) (x : PTm n) :
    Syn.subst σ (field j x) = field j (Syn.subst σ x) := at1_subst _ _ _

def body : PTm 2 :=
  let x := var 1
  convRow (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x)
    (field 6 x) (field 7 x) (field 8 x) (field 9 x) (field 10 x) (field 11 x) (var 0)

ipra_subst data [subst_pack]

theorem body_at (q ordinal c l K p a b tpos tneg den m d : PTm n) :
    Γ ⊢[PRAAx] inst2 body d (data q ordinal c l K p a b tpos tneg den m) ≐
      convRow q ordinal c l K p a b tpos tneg den m d := by
  let xs : Fin 12 → PTm n := ![q,ordinal,c,l,K,p,a,b,tpos,tneg,den,m]
  let x := data q ordinal c l K p a b tpos tneg den m
  have get (j : Fin 12) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  simp only [body,inst2,subst_convRow,subst_field,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have exactRow : Γ ⊢[PRAAx] convRow (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x)
      (field 5 x) (field 6 x) (field 7 x) (field 8 x) (field 9 x) (field 10 x) (field 11 x) d ≐
      convRow (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7) (xs 8) (xs 9) (xs 10) (xs 11) d := by
    ipra_congr (convRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
        (var 6) (var 7) (var 8) (var 9) (var 10) (var 11) (var 12) : PTm 13)
      with [get 0,get 1,get 2,get 3,get 4,get 5,get 6,get 7,get 8,get 9,get 10,get 11,.eqRefl _]
  simpa [xs] using exactRow

def convolution (q ordinal c l K p a b tpos tneg den m : PTm n) : PTm n :=
  sum body (succ m) (data q ordinal c l K p a b tpos tneg den m)

/-- The literal sampled convolution collapses to the weighted divisor
logarithm times the actual retained Dirichlet observation at the dividend. -/
theorem convolution_estimate (q ordinal c l K p a b tpos tneg den m B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] clocks m K p a b tpos tneg den)
    (hB : Γ ⊢[PRAAx] le m (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (convolution q ordinal c l K p a b tpos tneg den m)
      (qmul (primeSample q ordinal c K p m a b tpos tneg den) (divisorLogSum l m))
      (succ m*(B*sampleCost)) (unit p) := by
  let x := data q ordinal c l K p a b tpos tneg den m
  let A := primeSample q ordinal c K p m a b tpos tneg den
  let y := pairT A (logData l m)
  have rows : Γ ⊢[PRAAx] termsDistance body (multiplyBody RetainedPrimePowerConvolution.logBody) (succ m) x y (B*sampleCost) (unit p) := by
    refine .allI (.impI ?_)
    simp only [x,y,A,Syn.shift,subst_data,subst_pairT,subst_logData,subst_primeSample,
      subst_unit,subst_sampleCost,LeanProofs.IPRA.PTm.subst_mul,ConciseIPRA.PTm.subst_succ]
    let sh (X : PTm n) := Syn.shift X
    let Δ := Γ.map Fm.shift
    let j : PTm (n+1) := var 0
    let Δ' := lt j (succ (sh m)) :: Δ
    have hq' : Δ ⊢[PRAAx] le one (sh q) := Order.shift_one_le hq
    have hm' : Δ ⊢[PRAAx] le one (sh m) := Order.shift_one_le hm
    have hD' : Δ ⊢[PRAAx] le one (sh den) := Order.shift_one_le hD
    have hi' : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,subst_count] using hi.shift
    have hc' : Δ ⊢[PRAAx] le (phasePrecisionFloor (sh p)) (sh c) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]
        using hc.shift
    have hK' : Δ ⊢[PRAAx] clocks (sh m) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_clocks] using hK.shift
    have hB' : Δ ⊢[PRAAx] le (sh m) (unit (sh B)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_unit] using hB.shift
    have live : Δ' ⊢[PRAAx] lt j (succ (sh m)) := Prf.hyp0
    have near := conv_row_estimate (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b)
      (sh tpos) (sh tneg) (sh den) (sh m) j (sh B) hq'.wk hi'.wk hm'.wk (Order.shift_one_le hb).wk hD'.wk hc'.wk hK'.wk live hB'.wk
    have left := body_at (Γ := Δ') (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b)
      (sh tpos) (sh tneg) (sh den) (sh m) j
    have right := (multiply_body_at (Γ := Δ') RetainedPrimePowerConvolution.logBody
      (primeSample (sh q) (sh ordinal) (sh c) (sh K) (sh p) (sh m) (sh a) (sh b) (sh tpos) (sh tneg) (sh den))
      j (logData (sh l) (sh m))).eqTrans (qmul_congr (.eqRefl _) (log_body_at (sh l) (sh m) j))
    exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) near
  exact distance_congr (.eqRefl _) (sum_multiply RetainedPrimePowerConvolution.logBody A (succ m) (logData l m)) (.eqRefl _) (.eqRefl _)
    (sum_distance body (multiplyBody RetainedPrimePowerConvolution.logBody) (succ m) x y (B*sampleCost) (unit p) (unit_positive p) rows)

private def clockData (p m a b tpos tneg den : PTm n) : PTm n :=
  pack ![p,m,a,b,tpos,tneg,den]

ipra_subst clockData [subst_pack]

private def clockField (i : Fin 7) (x : PTm n) : PTm n := at1 (projections 7 i) x

private theorem subst_clockField {r : ℕ} (i : Fin 7) (σ : Fin n → PTm r) (x : PTm n) :
    Syn.subst σ (clockField i x) = clockField i (Syn.subst σ x) := at1_subst _ _ _

private def clockBody : PTm 2 :=
  let x := var 1
  let d := var 0
  rowClock (clockField 0 x) d (quo (clockField 1 x) d)
    (clockField 2 x) (clockField 3 x) (clockField 4 x) (clockField 5 x) (clockField 6 x)

private theorem clock_body_at (p m a b tpos tneg den d : PTm n) :
    Γ ⊢[PRAAx] inst2 clockBody d (clockData p m a b tpos tneg den) ≐
      rowClock p d (quo m d) a b tpos tneg den := by
  let xs : Fin 7 → PTm n := ![p,m,a,b,tpos,tneg,den]
  let x := clockData p m a b tpos tneg den
  have get (i : Fin 7) : Γ ⊢[PRAAx] clockField i x ≐ xs i := projections_pack xs i
  simp only [clockBody,inst2,subst_rowClock,subst_ap2,subst_clockField,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have read : Γ ⊢[PRAAx] rowClock (clockField 0 x) d (quo (clockField 1 x) d)
      (clockField 2 x) (clockField 3 x) (clockField 4 x) (clockField 5 x) (clockField 6 x) ≐
      rowClock (xs 0) d (quo (xs 1) d) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) := by
    ipra_congr (rowClock (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [get 0,.eqRefl _,congrAp2 quoF (get 1) (.eqRefl _),get 2,get 3,get 4,get 5,get 6]
  simpa [xs] using read

/-- A single precision meeting the actual row clocks at every divisor. -/
def coefficientClock (p m a b tpos tneg den : PTm n) : PTm n :=
  ap2 (sumF clockBody) (succ m) (clockData p m a b tpos tneg den)

ipra_subst coefficientClock [subst_clockData,subst_ap2]

theorem coefficient_clock_valid (p m a b tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] clocks m (coefficientClock p m a b tpos tneg den) p a b tpos tneg den := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_coefficientClock]
  let sh (X : PTm n) := Syn.shift X
  let d : PTm (n+1) := var 0
  let Δ := lt d (succ (sh m)) :: Γ.map Fm.shift
  have hd : Δ ⊢[PRAAx] lt d (succ (sh m)) := Prf.hyp0
  have bound := sum_term_le clockBody
    (x := clockData (sh p) (sh m) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)) hd
  exact le_congr (clock_body_at (sh p) (sh m) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) d)
    (.eqRefl _) bound

private def sampleRadius : PTm n := pw (num 3) (num 8)*num 3

private theorem dirichlet_bounded (q ordinal c K p m a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (primeSample q ordinal c K p m a b tpos tneg den) sampleRadius one := by
  have phase := ComplexQuarticVariation.weighted_phase_bound K p a b tpos tneg den m (.andI hm hD)
  have unitCap : Γ ⊢[PRAAx] bounded (ComplexQuarticVariation.weightedPhase K p a b tpos tneg den m)
      (num 3) one :=
    bounded_radius_mono _ _ _ _ _ (unit_positive K) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) (mul_le_mul_left (num 3) (rw_le K a b m))) phase
  exact bounded_product_one (ChangedLevelSampleProduct.sample_radius q ordinal c m (Common.pos_of_one_le hq) hi)
    unitCap

def logError (m : PTm n) : PTm n :=
  sampleRadius*RetainedValuationLogarithm.valuationError (succ m) m

/-- The Euler convolution reads as the log-weighted coefficient at the
same rational real part, under a common observation clock. -/
theorem derivative_coefficient (q ordinal c l K p a b tpos tneg den m B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] clocks m K p a b tpos tneg den)
    (hB : Γ ⊢[PRAAx] le m (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (convolution q ordinal c l K p a b tpos tneg den m)
      (qmul (primeSample q ordinal c K p m a b tpos tneg den) (logSample l m))
      ((succ m*(B*sampleCost))*unit l+logError m*unit p) (unit p*unit l) := by
  have u := unit_positive (Γ := Γ) l
  have logNear := distance_symmetric _ _ _ _ u (RetainedValuationLogarithm.divisor_log_at_dividend l m hm)
  have weighted := distance_mul_left_one u (dirichlet_bounded q ordinal c K p m a b tpos tneg den hq hi hm hD)
    logNear
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ (unit_positive p) u
    (convolution_estimate q ordinal c l K p a b tpos tneg den m B hq hi hm hb hD hc hK hB) weighted

/-- The literal arithmetic clocks supply the varying-real-part coefficient. -/
theorem derivative_at_coefficient_clock (q ordinal c l p a b tpos tneg den m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c) :
    let K := coefficientClock p m a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (convolution q ordinal c l K p a b tpos tneg den m)
      (qmul (primeSample q ordinal c K p m a b tpos tneg den) (logSample l m))
      ((succ m*(binaryLength m*sampleCost))*unit l+logError m*unit p) (unit p*unit l) :=
  derivative_coefficient q ordinal c l _ p a b tpos tneg den m (binaryLength m) hq hi hm hb hD hc
    (coefficient_clock_valid p m a b tpos tneg den) (binary_length_correct m).andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerCoefficient

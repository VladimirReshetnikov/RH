import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.RetainedValuationLogarithm
import IPRADerivations.Core.SumLemmas
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RawCharacterLogProductPowers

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
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalReciprocal (bounded_product_one bounded_power power power_succ subst_power)
open GaussianRootSchedule (binaryLength binary_length_correct)
open ComplexPhase (logSample subst_logSample)
open StandardGaussianFiniteFolds (naturalPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_symmetric)
open GaussianRationalPowerDifference (budget subst_budget distance_refl_zero bounded_power_integer)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ChangedLevelPrimeFactor (primeSample subst_primeSample sampleCost subst_sampleCost rowClock subst_rowClock)
open GeneratedExponentTables (count subst_count)
open RetainedEulerWeightedProduct (dirichlet_product logWeight)
open RawCharacterLogProductPowers (fold subst_fold log_power_at_divisor)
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

/-- The error radius for replacing the dividend log power by the
binomial fold in one original sampled divisor-convolution row. -/
def splitLogError (T k : PTm n) : PTm n := (T*(sampleRadius*sampleRadius))*budget (T+T) two k

ipra_subst splitLogError [sampleRadius,subst_budget]

/-- The literal Euler divisor row preserves the binomial log-power comparison.
The inactive rows of both folds are zero. -/
theorem split_log_row (q ordinal c l K p a b tpos tneg den m d T k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one den) (hT : Γ ⊢[PRAAx] le m (unit T)) :
    let A := convRow q ordinal c l K p a b tpos tneg den m d
    Γ ⊢[PRAAx] distanceBounded
      (qmul (power (logSample l m) k) A) (qmul (fold l d (quo m d) k) A)
      (splitLogError T k) (unit l) := by
  intro A
  let U := power (logSample l m) k
  let V := fold l d (quo m d) k
  have hunit := unit_positive (Γ := Γ) l
  refine divisor_orE (d := d) (N := m) ?_ ?_
  · let Δ := (divisorBit m d ≐ zero) :: Γ
    have wZero := divisor_log_zero (Γ := Δ) l m d Prf.hyp0
    have az : Δ ⊢[PRAAx] A ≐ qzero := (qmul_congr wZero (.eqRefl _)).eqTrans (qmul_zero_left _)
    have uz : Δ ⊢[PRAAx] qmul U A ≐ qzero := (qmul_congr (.eqRefl _) az).eqTrans (qmul_zero_right _)
    have vz : Δ ⊢[PRAAx] qmul V A ≐ qzero := (qmul_congr (.eqRefl _) az).eqTrans (qmul_zero_right _)
    exact distance_congr uz.eqSymm vz.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hunit.wk (zero_le _) (distance_refl_zero qzero (unit l) hunit.wk))
  · let Δ := (rem m d ≐ zero) :: (d ≐ succ (pred d)) :: Γ
    let e := quo m d
    have hd : Δ ⊢[PRAAx] d ≐ succ (pred d) := Prf.hyp1
    have hr : Δ ⊢[PRAAx] rem m d ≐ zero := Prf.hyp0
    have hle := dvd_le' hd hr (Common.pos_of_one_le hm.wk.wk)
    have dh := Common.one_le_of_pos hd
    have eh := AnalyticNumberTheory.BlockCross.one_le_quo dh hle
    have first := dirichlet_bounded q ordinal c K p d a b tpos tneg den hq.wk.wk hi.wk.wk dh hD.wk.wk
    have second := dirichlet_bounded q ordinal c K p e a b tpos tneg den hq.wk.wk hi.wk.wk eh hD.wk.wk
    have cap : Δ ⊢[PRAAx] bounded A (T*(sampleRadius*sampleRadius)) one :=
      bounded_product_one (divisor_log_bound l m d T (le_trans hle hT.wk.wk)) (bounded_product_one first second)
    have near := log_power_at_divisor l m d T k hd hm.wk.wk hr hT.wk.wk
    exact distance_congr (qmul_commutative A U) (qmul_commutative A V) (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one hunit.wk.wk cap near)

/-- Each active summand uses the same Dirichlet and Euler observations as
`body`, with the log powers of the two factors read through the binomial fold. -/
def higherBody : PTm 2 :=
  let x := sndT (var 1)
  qmul (fold (field 3 x) (var 0) (quo (field 11 x) (var 0)) (fstT (var 1)))
    (inst2 body (var 0) x)

private theorem higher_body_at (q ordinal c l K p a b tpos tneg den m d k : PTm n) :
    let x := data q ordinal c l K p a b tpos tneg den m
    Γ ⊢[PRAAx] inst2 higherBody d (pairT k x) ≐
      qmul (fold l d (quo m d) k) (convRow q ordinal c l K p a b tpos tneg den m d) := by
  intro x
  let xs : Fin 12 → PTm n := ![q,ordinal,c,l,K,p,a,b,tpos,tneg,den,m]
  let z := pairT k x
  have get (i : Fin 12) : Γ ⊢[PRAAx] field i (sndT z) ≐ xs i := by
    have h : Γ ⊢[PRAAx] field i (sndT z) ≐ field i x := by
      ipra_congr (field i (var 0) : PTm 1) with [snd_pair k x] using [subst_field]
    exact h.eqTrans (projections_pack xs i)
  have readClock : Γ ⊢[PRAAx] field 3 (sndT z) ≐ l := get 3
  have readDividend : Γ ⊢[PRAAx] field 11 (sndT z) ≐ m := get 11
  have readQuotient : Γ ⊢[PRAAx] quo (field 11 (sndT z)) d ≐ quo m d :=
    congrAp2 quoF readDividend (.eqRefl d)
  have readOrder : Γ ⊢[PRAAx] fstT z ≐ k := fst_pair k x
  have logEq : Γ ⊢[PRAAx] fold (field 3 (sndT z)) d (quo (field 11 (sndT z)) d) (fstT z) ≐
      fold l d (quo m d) k := by
    ipra_congr (fold (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [readClock,.eqRefl d,readQuotient,readOrder] using [subst_fold]
  have rowEq := (congrInst2 body (.eqRefl d) (snd_pair (Γ := Γ) k x)).eqTrans
    (body_at q ordinal c l K p a b tpos tneg den m d)
  have args : (fun i : Fin 2 => Syn.subst ![d, z] (![var 0, sndT (var 1)] i)) = ![d, sndT z] := by
    funext i
    fin_cases i
    · change Syn.subst ![d, z] (var 0) = d
      simp only [Syn.subst_var,Matrix.cons_val_zero]
    · change Syn.subst ![d, z] (sndT (var 1)) = sndT z
      rw [subst_sndT,Syn.subst_var]
      rfl
  change Γ ⊢[PRAAx] inst2 higherBody d z ≐
    qmul (fold l d (quo m d) k) (convRow q ordinal c l K p a b tpos tneg den m d)
  simp only [higherBody,inst2,GaussianRationalHorner.subst_qmul,subst_fold,subst_field,subst_ap2,
    subst_fstT,subst_sndT,Syn.subst_subst,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,args]
  exact qmul_congr logEq rowEq

/-- The finite Dirichlet convolution at internal log order `k`, with
literal Λ-weighted rows and the exact numerical binomial fold. -/
def higherConvolution (q ordinal c l K p a b tpos tneg den m k : PTm n) : PTm n :=
  sum higherBody (succ m) (pairT k (data q ordinal c l K p a b tpos tneg den m))

/-- Summing the individual product-log errors gives the comparison of the
actual finite higher-order and ordinary Euler convolutions. -/
theorem higher_convolution_near_weighted (q ordinal c l K p a b tpos tneg den m T k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one den) (hT : Γ ⊢[PRAAx] le m (unit T)) :
    Γ ⊢[PRAAx] distanceBounded (higherConvolution q ordinal c l K p a b tpos tneg den m k)
      (qmul (power (logSample l m) k) (convolution q ordinal c l K p a b tpos tneg den m))
      (succ m*splitLogError T k) (unit l) := by
  let x := data q ordinal c l K p a b tpos tneg den m
  let U := power (logSample l m) k
  have rows : Γ ⊢[PRAAx] termsDistance higherBody (multiplyBody body) (succ m) (pairT k x) (pairT U x)
      (splitLogError T k) (unit l) := by
    refine .allI (.impI ?_)
    simp only [x,U,Syn.shift,subst_data,subst_pairT,subst_unit,subst_splitLogError,subst_power,subst_logSample,
      ConciseIPRA.PTm.subst_succ]
    let sh (a : PTm n) := Syn.shift a
    let d : PTm (n+1) := var 0
    let Δ := Γ.map Fm.shift
    let Ω := lt d (succ (sh m)) :: Δ
    let x' := data (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh m)
    let U' := power (logSample (sh l) (sh m)) (sh k)
    have hi' : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,subst_count] using hi.shift
    have hT' : Δ ⊢[PRAAx] le (sh m) (unit (sh T)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_unit] using hT.shift
    have compare := split_log_row (Γ := Ω) (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b)
      (sh tpos) (sh tneg) (sh den) (sh m) d (sh T) (sh k)
      (Order.shift_one_le hq).wk hi'.wk (Order.shift_one_le hm).wk (Order.shift_one_le hD).wk hT'.wk
    have left := higher_body_at (Γ := Ω) (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b)
      (sh tpos) (sh tneg) (sh den) (sh m) d (sh k)
    have right := (multiply_body_at (Γ := Ω) body U' d x').eqTrans
      (qmul_congr (.eqRefl _) (body_at (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b)
        (sh tpos) (sh tneg) (sh den) (sh m) d))
    exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_symmetric _ _ _ _ (unit_positive _) compare)
  exact distance_congr (.eqRefl _) (sum_multiply body U (succ m) x) (.eqRefl _) (.eqRefl _)
    (sum_distance higherBody (multiplyBody body) (succ m) (pairT k x) (pairT U x)
      (splitLogError T k) (unit l) (unit_positive l) rows)

/-- At every numerical order the sampled higher Euler convolution gives
the next actual Dirichlet log-moment coefficient at the same rational point. -/
theorem higher_coefficient (q ordinal c l K p a b tpos tneg den m T k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] clocks m K p a b tpos tneg den)
    (hT : Γ ⊢[PRAAx] le m (unit T)) :
    let U := unit l
    let D := unit p*U
    let A := (succ m*(T*sampleCost))*U+logError m*unit p
    Γ ⊢[PRAAx] distanceBounded (higherConvolution q ordinal c l K p a b tpos tneg den m k)
      (qmul (primeSample q ordinal c K p m a b tpos tneg den) (power (logSample l m) (succ k)))
      ((succ m*splitLogError T k)*D+(pw T k*A)*U) (U*D) := by
  intro U D A
  let log := logSample l m
  let weight := power log k
  let value := primeSample q ordinal c K p m a b tpos tneg den
  have first := higher_convolution_near_weighted q ordinal c l K p a b tpos tneg den m T k hq hi hm hD hT
  have second := derivative_coefficient q ordinal c l K p a b tpos tneg den m T hq hi hm hb hD hc hK hT
  have radius := bounded_power_integer log T k (NonprincipalHarmonicLogDyadicBound.log_sample_bounded l m T hm hT)
  have hU : Γ ⊢[PRAAx] le one U := unit_positive _
  have hden : Γ ⊢[PRAAx] le one D := positive_product _ _ (unit_positive _) hU
  have endpoint : Γ ⊢[PRAAx] qmul weight (qmul value log) ≐ qmul value (power log (succ k)) :=
    (qmul_associative weight value log).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative weight value) (.eqRefl _)).eqTrans
        ((qmul_associative value weight log).eqTrans (qmul_congr (.eqRefl _) (power_succ _ _).eqSymm)))
  exact distance_congr (.eqRefl _) endpoint (.eqRefl _) (.eqRefl _)
    (GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hU hden first
      (distance_mul_left_one hden radius second))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerCoefficient

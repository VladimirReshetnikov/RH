import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightVaryingConvolution
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerCutoffClock
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalPrefixStep

/-! Payment for the principal Euler convolution at the original varying
rational real part, with its literal principal logarithmic prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightVaryingConvolutionEstimate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorCases (divisor_orE)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' dvd_le')
open GaussianRationalHorner (qmul qzero positive_product)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (power_one qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left bounded_product_one_right)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same distance_symmetric)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_one unit unit_positive subst_unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalRightVaryingConvolution (data subst_data eulerBody dirichletBody euler_body_at dirichlet_body_at
  divisorRow divisorBody divisor_body_at convolution convolutionBody convolution_body_at convolution_as_hyperbola
  dirichletOrderBody weighted_dirichlet_body_at)
open PrincipalRightUnitArithmetic (unitDirichletRow subst_unitDirichletRow unit_dirichlet_row_product)
open RetainedVaryingEulerCoefficient (clocks clock_at subst_clocks)
open RetainedVaryingEulerCutoff (cutoffClocks)
open RetainedVaryingEulerCutoffClock (cutoffClock cutoff_clock_valid)
open RetainedVaryingEulerLogCutoff (orderData subst_orderData)
open RetainedGaussianDirichletHyperbola (factorBody)
open RetainedPrimePowerConvolution (divisorBit divisorLog divisorLogSum divisor_log_zero divisor_log_bound
  logData subst_logData log_body_at)
open RetainedValuationLogarithm (valuationError divisor_log_at_dividend)
open RetainedEulerWeightedProduct (logWeight)
open RawCharacterRightStripTail (power_weight)
open ComplexQuarticVariation (weight weight_bound)
open ComplexPhase (logSample)
open PrincipalTaylorCommonHead (unitSample)
open PrimeRemainderPrincipalPrefixStep (logHead logData log_row_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem divisor_row_read (q l K p a b u v den m d : PTm n) :
    let R (t : PTm n) := unitDirichletRow q K p t a b u v den
    Γ ⊢[PRAAx] divisorRow eulerBody dirichletBody m d (data q l K p a b u v den) ≐
      qmul (divisorLog l m d) (qmul (R d) (R (quo m d))) := by
  intro R
  let S := StandardGaussianFiniteFolds.naturalPoint (divisorBit m d)
  let V := logWeight l d
  have read : Γ ⊢[PRAAx] divisorRow eulerBody dirichletBody m d (data q l K p a b u v den) ≐
      qmul S (qmul (qmul V (R d)) (R (quo m d))) :=
    qmul_congr (.eqRefl S) (qmul_congr (euler_body_at q l K p a b u v den d)
      (dirichlet_body_at q l K p a b u v den (quo m d)))
  exact read.eqTrans ((qmul_congr (.eqRefl S) (qmul_associative V (R d) (R (quo m d)))).eqTrans
    (qmul_associative S V (qmul (R d) (R (quo m d)))).eqSymm)

private theorem divisor_row_near (q l K p a b u v den m d B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m)
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] clocks m K p a b u v den)
    (hd : Γ ⊢[PRAAx] lt d (succ m)) (hB : Γ ⊢[PRAAx] le m (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (divisorRow eulerBody dirichletBody m d (data q l K p a b u v den))
      (qmul (unitDirichletRow q K p m a b u v den) (divisorLog l m d))
      (B*num 316) (unit p) := by
  let R (t : PTm n) := unitDirichletRow q K p t a b u v den
  let L := divisorLog l m d
  have hp := unit_positive (Γ := Γ) p
  refine divisor_orE (d := d) (N := m) ?_ ?_
  · let Δ := (divisorBit m d ≐ zero)::Γ
    have hL := divisor_log_zero (Γ := Δ) l m d Prf.hyp0
    have first := (divisor_row_read (Γ := Δ) q l K p a b u v den m d).eqTrans
      ((qmul_congr hL (.eqRefl (qmul (R d) (R (quo m d))))).eqTrans (qmul_zero_left _))
    have second := (qmul_commutative (R m) L).eqTrans ((qmul_congr hL (.eqRefl (R m))).eqTrans (qmul_zero_left _))
    exact distance_congr first.eqSymm second.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hp.wk (zero_le _) (distance_refl_zero qzero (unit p) hp.wk))
  · let Δ := (rem m d ≐ zero)::(d ≐ succ (pred d))::Γ
    have dPos : Δ ⊢[PRAAx] d ≐ succ (pred d) := Prf.hyp1
    have dDiv : Δ ⊢[PRAAx] rem m d ≐ zero := Prf.hyp0
    have dLive := Common.one_le_of_pos dPos
    have dm := dvd_le' dPos dDiv (Common.pos_of_one_le hm.wk.wk)
    have quoLive := BlockCross.one_le_quo dLive dm
    have read : Δ ⊢[PRAAx] R (d*quo m d) ≐ R m := by
      ipra_congr (unitDirichletRow (var 0) (var 1) (var 2) (var 3) (var 4)
        (var 5) (var 6) (var 7) (var 8) : PTm 9)
        with [.eqRefl q,.eqRefl K,.eqRefl p,(eq_of_dvd' dPos dDiv).eqSymm,
          .eqRefl a,.eqRefl b,.eqRefl u,.eqRefl v,.eqRefl den]
        using [subst_unitDirichletRow]
    have near := unit_dirichlet_row_product q K p d (quo m d) a b u v den hq.wk.wk dLive quoLive
      hb.wk.wk hden.wk.wk (clock_at m K p a b u v den d hK.wk.wk hd.wk.wk)
    have hL := divisor_log_bound l m d B (le_trans dm hB.wk.wk)
    exact distance_congr (divisor_row_read q l K p a b u v den m d).eqSymm
      ((qmul_congr (.eqRefl L) read).eqTrans (qmul_commutative L (R m))) (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one hp.wk.wk hL near)

theorem convolution_near_divisor_log (q l K p a b u v den m B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] le one b)
    (hden : Γ ⊢[PRAAx] le one den) (hK : Γ ⊢[PRAAx] clocks m K p a b u v den)
    (hB : Γ ⊢[PRAAx] le m (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (convolution eulerBody dirichletBody m (data q l K p a b u v den))
      (qmul (unitDirichletRow q K p m a b u v den) (divisorLogSum l m)) (succ m*(B*num 316)) (unit p) := by
  let x := data q l K p a b u v den
  let R := unitDirichletRow q K p m a b u v den
  let y := pairT R (RetainedPrimePowerConvolution.logData l m)
  let e := divisorBody eulerBody dirichletBody
  let f := multiplyBody RetainedPrimePowerConvolution.logBody
  have rows : Γ ⊢[PRAAx] termsDistance e f (succ m) (pairT m x) y (B*num 316) (unit p) := by
    refine .allI (.impI ?_)
    simp only [x,y,R,Syn.shift,subst_pairT,subst_data,subst_unitDirichletRow,subst_logData,
      subst_unit,PTm.subst_succ,PTm.subst_mul,PTm.subst_num]
    let sh (t : PTm n) := Syn.shift t
    let d : PTm (n+1) := var 0
    let Δ := lt d (succ (sh m))::Γ.map Fm.shift
    have hK' : Δ ⊢[PRAAx] clocks (sh m) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_clocks] using hK.shift.wk
    have hB' : Δ ⊢[PRAAx] le (sh m) (unit (sh B)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_unit] using hB.shift.wk
    have near := divisor_row_near (sh q) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
      (sh m) d (sh B) (Order.shift_one_le hq).wk (Order.shift_one_le hm).wk (Order.shift_one_le hb).wk
      (Order.shift_one_le hden).wk hK' Prf.hyp0 hB'
    have left := divisor_body_at (Γ := Δ) eulerBody dirichletBody (sh m) d
      (data (sh q) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den))
    have right := (multiply_body_at (Γ := Δ) RetainedPrimePowerConvolution.logBody
      (unitDirichletRow (sh q) (sh K) (sh p) (sh m) (sh a) (sh b) (sh u) (sh v) (sh den))
      d (RetainedPrimePowerConvolution.logData (sh l) (sh m))).eqTrans
        (qmul_congr (.eqRefl _) (log_body_at (sh l) (sh m) d))
    exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) near
  exact distance_congr (.eqRefl _) (sum_multiply RetainedPrimePowerConvolution.logBody R (succ m)
    (RetainedPrimePowerConvolution.logData l m)) (.eqRefl _) (.eqRefl _)
    (GaussianRationalRiemannRefinement.sum_distance e f (succ m) (pairT m x) y (B*num 316) (unit p)
      (unit_positive p) rows)

/-- At every real coordinate at least one, the actual principal row is
bounded by 3/m uniformly in the gap and the observation clocks. -/
theorem principal_row_bound (q K p a b u v den m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le b a) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (unitDirichletRow q K p m a b u v den) (num 3) m := by
  have decay := power_weight one K a b m hb (le_congr (one_mul b).eqSymm (.eqRefl _) ha) hm
  have w : Γ ⊢[PRAAx] bounded (weight K a b m) one m :=
    bounded_radius_mono _ _ _ _ _ (unit_positive K) hm
      (le_congr ((congrMul (pw_one m) (.eqRefl _)).eqTrans (mul_comm _ _)) (one_mul _).eqSymm decay)
      (weight_bound K a b m)
  have phase := ComplexPhaseMagnitude.sample_bound_three p m u v den (.andI hm hden)
  have mask : Γ ⊢[PRAAx] bounded (unitSample q m) one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  exact bound_congr (.eqRefl _) ((one_mul _).eqTrans (one_mul _)) (.eqRefl _)
    (bounded_product_one_left hm mask (bounded_product_one_right hm w phase))

private theorem row_near_logarithm (q l K p a b u v den m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le b a) (hden : Γ ⊢[PRAAx] le one den) :
    let R := unitDirichletRow q K p m a b u v den
    Γ ⊢[PRAAx] distanceBounded (qmul R (divisorLogSum l m)) (qmul R (logSample l m))
      (num 12*succ m) (unit l) := by
  intro R
  have hl := unit_positive (Γ := Γ) l
  have near := distance_symmetric _ _ _ _ hl (divisor_log_at_dividend l m hm)
  have first := distance_mul_left hm hl (principal_row_bound q K p a b u v den m hm hb ha hden) near
  have twice : Γ ⊢[PRAAx] le (two+two*m) (num 4*m) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left two (add_le_add_left m hm))
  have price : Γ ⊢[PRAAx] le ((num 3*valuationError (succ m) m)*unit l)
      ((num 12*succ m)*(m*unit l)) :=
    le_congr (by unfold valuationError; ipra_ring) (by ipra_ring)
      (mul_le_mul_left (num 3*succ m*unit l) twice)
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hm hl) hl price first

/-- Combine the finite product and logarithm payments at the same
variable rational point. -/
theorem convolution_near_logarithm (q l K p a b u v den m B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) (hden : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] clocks m K p a b u v den) (hB : Γ ⊢[PRAAx] le m (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (convolution eulerBody dirichletBody m (data q l K p a b u v den))
      (qmul (unitDirichletRow q K p m a b u v den) (logSample l m))
      ((succ m*(B*num 316))*unit l+(num 12*succ m)*unit p) (unit p*unit l) :=
  GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ (unit_positive p) (unit_positive l)
    (convolution_near_divisor_log q l K p a b u v den m B hq hm hb hden hK hB)
    (row_near_logarithm q l K p a b u v den m hm hb ha hden)

private theorem first_log_row_at (q l K p a b u v den t : PTm n) :
    Γ ⊢[PRAAx] inst2 dirichletOrderBody t (orderData l zero one (data q l K p a b u v den)) ≐
      qmul (unitDirichletRow q K p t a b u v den) (logSample l t) :=
  (weighted_dirichlet_body_at q l K p a b u v den zero one t).eqTrans
    ((qmul_congr (power_one _ (RationalGaussianEmbedding.embed_canonical _)) (.eqRefl _)).eqTrans
      (qmul_commutative _ _))

def logarithmicPrefix (q l K p a b u v den X : PTm n) : PTm n :=
  sum (shiftBody dirichletOrderBody) X (orderData l zero one (data q l K p a b u v den))

/-- At the common log and phase clock the order-one prefix is the
literal log prefix used by the principal divided difference. -/
theorem logarithmic_prefix_eq (q K p a b u v den X : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] logarithmicPrefix q p K p a b u v den X ≐ logHead X q K p a b u v den := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let sh (w : PTm n) := Syn.shift w
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X)::Γ.map Fm.shift
  rw [inst2_shiftBody]
  have left := first_log_row_at (Γ := Δ) (sh q) (sh p) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) (succ i)
  have right := log_row_at (Γ := Δ) (sh q) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) i
    (Order.shift_one_le hq).wk
  simpa only [Δ,i,sh,Syn.shift,subst_orderData,subst_data,PrimeRemainderPrincipalPrefixStep.subst_logData,
    one,PTm.subst_zero,PTm.subst_succ] using left.eqTrans right.eqSymm

/-- A uniform error at each original integer in the positive prefix. -/
def rowBudget (X B l p : PTm n) : PTm n :=
  (succ X*(B*num 316))*unit l+(num 12*succ X)*unit p

ipra_subst rowBudget [subst_unit,PTm.subst_num,PTm.subst_succ,PTm.subst_mul,PTm.subst_add]

theorem hyperbolic_near_logarithmic_prefix (q l K p a b u v den X B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hden : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] cutoffClocks X K p a b u v den) (hB : Γ ⊢[PRAAx] le X (unit B)) :
    let x := data q l K p a b u v den
    Γ ⊢[PRAAx] distanceBounded (sum (factorBody eulerBody dirichletBody) X (pairT X x))
      (logarithmicPrefix q l K p a b u v den X) (X*rowBudget X B l p) (unit p*unit l) := by
  intro x
  let f := convolutionBody eulerBody dirichletBody
  let g := shiftBody dirichletOrderBody
  have hlp := positive_product _ _ (unit_positive (Γ := Γ) p) (unit_positive l)
  have rows : Γ ⊢[PRAAx] termsDistance f g X x (orderData l zero one x) (rowBudget X B l p) (unit p*unit l) := by
    refine .allI (.impI ?_)
    simp only [x,Syn.shift,subst_data,subst_orderData,subst_rowBudget,subst_unit,PTm.subst_mul,
      one,PTm.subst_zero,PTm.subst_succ]
    rw [convolution_body_at,inst2_shiftBody]
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh X)::Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] le (succ i) (sh X) := Prf.hyp0
    have cert : Δ ⊢[PRAAx] clocks (succ i) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) :=
      Prf.impE hK.allOpen.wk Prf.hyp0
    have hB' : Δ ⊢[PRAAx] le (sh X) (unit (sh B)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_unit] using hB.shift.wk
    have near := convolution_near_logarithm (sh q) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
      (succ i) (sh B) (Order.shift_one_le hq).wk (Common.one_le_succ i) (Order.shift_one_le hb).wk
      (Order.shift_le ha).wk (Order.shift_one_le hden).wk cert (le_trans hi hB')
    have hstep := Order.succ_le_succ hi
    have budget : Δ ⊢[PRAAx] le
        ((succ (succ i)*(sh B*num 316))*unit (sh l)+(num 12*succ (succ i))*unit (sh p))
        (rowBudget (sh X) (sh B) (sh l) (sh p)) :=
      add_le_add₂ (mul_le_mul_right _ (mul_le_mul_right _ hstep)) (mul_le_mul_right _ (mul_le_mul_left _ hstep))
    have read := first_log_row_at (Γ := Δ) (sh q) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) (succ i)
    exact distance_congr (.eqRefl _) read.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same
        (positive_product _ _ (unit_positive (sh p)) (unit_positive (sh l))) budget near)
  exact distance_congr (convolution_as_hyperbola eulerBody dirichletBody X x) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (GaussianRationalRiemannRefinement.sum_distance f g X x (orderData l zero one x) (rowBudget X B l p)
      (unit p*unit l) hlp rows)

/-- One computed cutoff clock compares the actual variable principal
Euler product to the original principal logarithmic prefix. -/
theorem hyperbolic_at_computed_clock (q floor p a b u v den X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hden : Γ ⊢[PRAAx] le one den) :
    let K := cutoffClock X floor p a b u v den
    let x := data q p K p a b u v den
    Γ ⊢[PRAAx] distanceBounded (sum (factorBody eulerBody dirichletBody) X (pairT X x))
      (logHead X q K p a b u v den) (X*rowBudget X (binaryLength X) p p) (unit p*unit p) :=
  distance_congr (.eqRefl _) (logarithmic_prefix_eq q _ p a b u v den X hq) (.eqRefl _) (.eqRefl _)
    (hyperbolic_near_logarithmic_prefix q p _ p a b u v den X _ hq hb ha hden
      (cutoff_clock_valid X floor p a b u v den) (binary_length_correct X).andE₁)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightVaryingConvolutionEstimate

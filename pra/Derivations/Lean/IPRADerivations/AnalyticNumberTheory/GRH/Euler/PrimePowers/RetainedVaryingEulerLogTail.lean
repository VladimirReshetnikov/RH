import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawTerminalCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.GaussianDyadicHyperbolaTail

/-! A common dyadic row bound for all numerical orders in the finite
sampled Euler product. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogTail

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis
open ComplexPhase (logSample)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive bounded_radius_mono_one bounded_radius_mono_den)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power bounded_product_one bound_congr)
open GaussianRationalPowerDifference (bounded_power_integer)
open GaussianReciprocalHorner (qmul_associative)
open NonprincipalHarmonicLogDyadicBound (log_sample_bounded)
open ChangedLevelPrimeFactor (primeSample)
open RetainedPrimePowerConvolution (log_weight_bound)
open RetainedVaryingEulerCoefficient (eulerTerm)
open RetainedEulerWeightedProduct (logWeight)
open RetainedPrimePowerEulerLine (source subst_source)
open RetainedVaryingEulerCutoff (data subst_data dirichletBody eulerBody dirichlet_body_at euler_body_at)
open RetainedVaryingEulerLogCutoff (orderData subst_orderData weighted_body_at eulerOrderBody dirichletOrderBody)
open GaussianDyadicRowTail (rows cutoff subst_cutoff)
open GaussianDyadicHyperbolaTail (thresholdAt rectangular_at_hyperbola_at)
open RetainedGaussianHyperbolaTail (rectangularProduct hyperbolicProduct)
open RawCharacterDyadicRate (gap subst_gap)
open RawCharacterFractionalLogWeight (stride subst_stride weighted_factor_bound_at_gap)
open PrincipalRawTerminalCutoff (stepsTo final_band)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The same shell stride pays the Euler factor's extra Mangoldt logarithm
and every member of the binomial family. -/
def rate (b k : PTm n) : PTm n := stride (succ k) b

def mass (b k : PTm n) : PTm n := pw (rate b k) (succ k)*num 17

ipra_subst rate [subst_stride,PTm.subst_succ]
ipra_subst mass [subst_rate,PTm.subst_succ,PTm.subst_num,pw]

private theorem actual_band (N d r : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le (unit (r*d)) N) :
    let u := r+stepsTo N one d r
    Γ ⊢[PRAAx] le (unit (u*d)) N ⋏ le N (unit (d*succ u)) := by
  intro u
  have beginning : Γ ⊢[PRAAx] le (PrincipalRegularizedCofinalTail.cutoff one d r) N :=
    le_congr ((one_mul _).eqTrans (congrAp2 powF (mul_comm d r) (.eqRefl two))).eqSymm (.eqRefl _) hN
  have band := final_band N one d r (le_refl one) hd beginning
  have exactN : Γ ⊢[PRAAx] quo N one ≐ N :=
    Division.quo_eq_mul (.eqRefl (succ zero)) (one_mul N).eqSymm
  exact .andI
    (le_congr (congrAp2 powF (mul_comm d u) (.eqRefl two)) exactN band.andE₁)
    (le_congr exactN (.eqRefl _) band.andE₂)

private theorem gap_of_strict (a b : PTm n) (ha : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] gap b a b :=
  .andI (le_trans (le_succ_self b) ha)
    (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))

/-- Both literal factors have an original-index bound at every requested
shell and log order at an independently certified strict-right gap. -/
theorem factors_at_shell_at_gap (q o c l K p a b g tpos tneg den N k j r : PTm n)
    (hs : Γ ⊢[PRAAx] source q o c p den)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g) (hgap : Γ ⊢[PRAAx] gap g a b)
    (hj : Γ ⊢[PRAAx] le j k) (hN : Γ ⊢[PRAAx] le (unit (r*rate g k)) N) :
    let W := power (logSample l N) j
    let A := primeSample q o c K p N a b tpos tneg den
    Γ ⊢[PRAAx] bounded (qmul W A) (mass g k) (N*unit r) ⋏
      bounded (qmul W (eulerTerm q o c l K p a b tpos tneg den N)) (mass g k) (N*unit r) := by
  intro W A
  let d := rate g k
  let u := r+stepsTo N one d r
  let B := d*succ u
  let L := logWeight l N
  have hd : Γ ⊢[PRAAx] le one d := positive_product _ _ (Common.one_le_succ _) hg
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ hd (Common.one_le_succ _)
  have hn := le_trans (unit_positive _) hN
  have band := actual_band N d r hd hN
  have weight : Γ ⊢[PRAAx] bounded W (pw B j) one :=
    bounded_power_integer _ B j (log_sample_bounded l N B hn band.andE₂)
  have dirichlet := bounded_radius_mono_one (pw_le_pw_exp hB (le_trans hj (le_succ_self _))) weight
  have log := log_weight_bound l N B band.andE₂
  have exp : Γ ⊢[PRAAx] le (pw B j*B) (pw B (succ k)) :=
    le_congr (pw_succ B j) (.eqRefl _) (pw_le_pw_exp hB (Order.succ_le_succ hj))
  have euler := bounded_radius_mono_one exp (bounded_product_one weight log)
  have hden : Γ ⊢[PRAAx] le one (N*unit r) := positive_product _ _ hn (unit_positive r)
  have pay : Γ ⊢[PRAAx] le (N*unit r) (num 16*(N*unit u)) :=
    le_trans (mul_le_mul_left N (unit_monotone (le_add_right _ _)))
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (N*unit u) (Common.one_le_succ (num 15))))
  have read (z : PTm n) (hz : Γ ⊢[PRAAx] bounded z (pw B (succ k)) one) :
      Γ ⊢[PRAAx] bounded (qmul z A) (mass g k) (N*unit r) :=
    bounded_radius_mono_den hden pay
      (weighted_factor_bound_at_gap z q o c K p N a b g tpos tneg den B (succ k) u
        hs.andE₁ hs.andE₂.andE₁ hs.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₂.andE₁
        hb hgap hs.andE₂.andE₂.andE₂.andE₂ band.andE₁ (le_refl _) hz)
  exact .andI (read W dirichlet)
    (bound_congr (qmul_associative W L A) (.eqRefl _) (.eqRefl _) (read (qmul W L) euler))

/-- Both literal factors have an original-index bound at every requested
shell and log order, even when the index falls in a later partial shell. -/
theorem factors_at_shell (q o c l K p a b tpos tneg den N k j r : PTm n)
    (hs : Γ ⊢[PRAAx] source q o c p den)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hj : Γ ⊢[PRAAx] le j k) (hN : Γ ⊢[PRAAx] le (unit (r*rate b k)) N) :
    let W := power (logSample l N) j
    let A := primeSample q o c K p N a b tpos tneg den
    Γ ⊢[PRAAx] bounded (qmul W A) (mass b k) (N*unit r) ⋏
      bounded (qmul W (eulerTerm q o c l K p a b tpos tneg den N)) (mass b k) (N*unit r) :=
  factors_at_shell_at_gap q o c l K p a b b tpos tneg den N k j r hs hb hb (gap_of_strict a b ha) hj hN

/-- Both independently weighted terms satisfy the original dyadic row
condition on one common stride for all orders in the binomial fold. -/
theorem dyadic_factor_rows_at_gap (euler : Bool) (q o c l K p a b g tpos tneg den k j s : PTm n)
    (hs : Γ ⊢[PRAAx] source q o c p den)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g) (hgap : Γ ⊢[PRAAx] gap g a b)
    (hj : Γ ⊢[PRAAx] le j k) (hS : Γ ⊢[PRAAx] le s k) :
    let x := orderData l j s (data q o c l K p a b tpos tneg den)
    Γ ⊢[PRAAx] rows (shiftBody (if euler then eulerOrderBody else dirichletOrderBody)) x
      (rate g k) (mass g k) := by
  intro x
  refine .allI (.allI (.impI ?_))
  let sh (z : PTm n) := Syn.shift (Syn.shift z)
  let r : PTm (n+2) := var (Fin.succ (0 : Fin (n+1)))
  let i : PTm (n+2) := var 0
  let N := succ i
  let D := cutoff (rate (sh g) (sh k)) r
  let Δ := le D N :: (Γ.map Fm.shift).map Fm.shift
  let X := data (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
  let y := orderData (sh l) (sh j) (sh s) X
  have src : Δ ⊢[PRAAx] source (sh q) (sh o) (sh c) (sh p) (sh den) := by
    simpa only [sh,Syn.shift,Fm.shift,subst_source] using hs.shift.shift.wk
  have pos : Δ ⊢[PRAAx] le one (sh b) := (Order.shift_one_le (Order.shift_one_le hb)).wk
  have gapPos : Δ ⊢[PRAAx] le one (sh g) := (Order.shift_one_le (Order.shift_one_le hg)).wk
  have gap' : Δ ⊢[PRAAx] gap (sh g) (sh a) (sh b) := by
    simpa only [sh,Syn.shift,Fm.shift,subst_gap] using hgap.shift.shift.wk
  have top : Δ ⊢[PRAAx] le D N := Prf.hyp0
  have base (t : PTm (n+2)) (h : Δ ⊢[PRAAx] le t (sh k)) :=
    factors_at_shell_at_gap (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b) (sh g) (sh tpos) (sh tneg)
      (sh den) N (sh k) t r src pos gapPos gap' h top
  have point : Δ ⊢[PRAAx] bounded (inst2 (if euler then eulerOrderBody else dirichletOrderBody) N y)
      (mass (sh g) (sh k)) (N*unit r) := by
    cases euler
    · have h := (base (sh s) (Order.shift_le (Order.shift_le hS)).wk).andE₁
      have read := (weighted_body_at (Γ := Δ) false dirichletBody (sh l) (sh j) (sh s) X N).eqTrans
        (qmul_congr (.eqRefl _) (dirichlet_body_at (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b)
          (sh tpos) (sh tneg) (sh den) N))
      exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) h
    · have h := (base (sh j) (Order.shift_le (Order.shift_le hj)).wk).andE₂
      have read := (weighted_body_at (Γ := Δ) true eulerBody (sh l) (sh j) (sh s) X N).eqTrans
        (qmul_congr (.eqRefl _) (euler_body_at (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b)
          (sh tpos) (sh tneg) (sh den) N))
      exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) h
  simpa only [x,y,X,N,D,i,r,Δ,sh,Syn.shift,inst2_shiftBody,subst_data,subst_orderData,subst_cutoff,
    subst_rate,subst_mass,subst_unit,Syn.subst_var,PTm.subst_succ,PTm.subst_mul] using point

/-- Both independently weighted terms satisfy the original dyadic row
condition on one common stride for all orders in the binomial fold. -/
theorem dyadic_factor_rows (euler : Bool) (q o c l K p a b tpos tneg den k j s : PTm n)
    (hs : Γ ⊢[PRAAx] source q o c p den)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hj : Γ ⊢[PRAAx] le j k) (hS : Γ ⊢[PRAAx] le s k) :
    let x := orderData l j s (data q o c l K p a b tpos tneg den)
    Γ ⊢[PRAAx] rows (shiftBody (if euler then eulerOrderBody else dirichletOrderBody)) x
      (rate b k) (mass b k) :=
  dyadic_factor_rows_at_gap euler q o c l K p a b b tpos tneg den k j s
    hs hb hb (gap_of_strict a b ha) hj hS

/-- At a fixed internal order, a single rate and mass bound pay for the
pairs omitted by hyperbolic truncation at any requested precision. -/
theorem rectangular_near_hyperbola_at_gap (q o c l K p a b g tpos tneg den k j X E : PTm n)
    (hs : Γ ⊢[PRAAx] source q o c p den)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g) (hgap : Γ ⊢[PRAAx] gap g a b)
    (hj : Γ ⊢[PRAAx] le j k) (hE : Γ ⊢[PRAAx] le one E)
    (hX : Γ ⊢[PRAAx] le (thresholdAt (rate g k) (mass g k) (mass g k) E) X) :
    let x := orderData l j (monus k j) (data q o c l K p a b tpos tneg den)
    Γ ⊢[PRAAx] distanceBounded (rectangularProduct eulerOrderBody dirichletOrderBody X x)
      (hyperbolicProduct eulerOrderBody dirichletOrderBody X x) two E := by
  intro x
  have orderBound : Γ ⊢[PRAAx] le (monus k j) k := Common.monus_le_self _ _
  have weight : Γ ⊢[PRAAx] le one (rate g k) := positive_product _ _ (Common.one_le_succ _) hg
  exact rectangular_at_hyperbola_at eulerOrderBody dirichletOrderBody X x (rate g k) (mass g k) (mass g k) E
    weight (dyadic_factor_rows_at_gap true q o c l K p a b g tpos tneg den k j (monus k j) hs hb hg hgap hj orderBound)
    (dyadic_factor_rows_at_gap false q o c l K p a b g tpos tneg den k j (monus k j) hs hb hg hgap hj orderBound) hE hX

/-- At a fixed internal order, a single rate and mass bound pay for the
pairs omitted by hyperbolic truncation at any requested precision. -/
theorem rectangular_near_hyperbola (q o c l K p a b tpos tneg den k j X E : PTm n)
    (hs : Γ ⊢[PRAAx] source q o c p den)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hj : Γ ⊢[PRAAx] le j k) (hE : Γ ⊢[PRAAx] le one E)
    (hX : Γ ⊢[PRAAx] le (thresholdAt (rate b k) (mass b k) (mass b k) E) X) :
    let x := orderData l j (monus k j) (data q o c l K p a b tpos tneg den)
    Γ ⊢[PRAAx] distanceBounded (rectangularProduct eulerOrderBody dirichletOrderBody X x)
      (hyperbolicProduct eulerOrderBody dirichletOrderBody X x) two E :=
  rectangular_near_hyperbola_at_gap q o c l K p a b b tpos tneg den k j X E
    hs hb hb (gap_of_strict a b ha) hj hE hX

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogTail

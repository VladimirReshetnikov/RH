import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightVaryingConvolution
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogTail
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeightRational
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeightExponent

/-! Fixed-gap tails for the actual principal Euler and Dirichlet moment
prefixes. They use the same dyadic shells as the retained moments. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightVaryingLogTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (power bounded_product_one bounded_product_one_left bounded_product_one_right bound_congr)
open GaussianRationalPowerDifference (bounded_power_integer)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono bounded_radius_mono_one bounded_radius_mono_den)
open GaussianRationalFiniteSum (sum)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianReciprocalHorner (qmul_associative)
open GaussianExponentialReference (unit_monotone)
open ComplexPhase (logSample)
open ComplexQuarticVariation (weight weight_bound)
open PrincipalTaylorCommonHead (unitSample)
open PrincipalRightUnitArithmetic (unitDirichletRow)
open PrincipalRightVaryingConvolution (data subst_data weighted_dirichlet_body_at weighted_euler_body_at
  dirichletOrderBody eulerOrderBody)
open RetainedVaryingEulerLogCutoff (orderData subst_orderData)
open RetainedVaryingEulerLogTail (rate mass subst_rate subst_mass)
open RetainedPrimePowerConvolution (log_weight_bound)
open RetainedEulerWeightedProduct (logWeight)
open NonprincipalHarmonicLogDyadicBound (log_sample_bounded)
open RawCharacterRightStripTail (fraction_weight)
open RawCharacterFractionalLogWeight (stride)
open PrincipalRawTerminalCutoff (stepsTo final_band)
open GaussianDyadicRowTail (rows cutoff subst_cutoff finite_tail_linear)
open GaussianDyadicHyperbolaTail (thresholdAt rectangular_at_hyperbola_at)
open RetainedGaussianHyperbolaTail (rectangularProduct hyperbolicProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- If the actual rational point is at least `1+1/d`, its root weight
uses dyadic shells at rate d independently of the literal denominator b. -/
theorem fraction_weight_at_gap (r K a b d N : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d)
    (hGap : Γ ⊢[PRAAx] le (succ d*b) (a*d))
    (hN : Γ ⊢[PRAAx] le (unit (r*d)) N) :
    Γ ⊢[PRAAx] le ((N*unit r)*rootWeight K a b N) (unit K) := by
  have hbd : Γ ⊢[PRAAx] le one (b*d) := positive_product _ _ hb hd
  have hn := le_trans (unit_positive _) hN
  have actual : Γ ⊢[PRAAx] rootWeight K a b N ≐ rootWeight K (a*d) (b*d) N :=
    rw_equivalent_exponents K N hb hbd (by ipra_ring)
  have reference : Γ ⊢[PRAAx] rootWeight K (succ d) d N ≐ rootWeight K (succ d*b) (b*d) N :=
    rw_equivalent_exponents K N hd hbd (by ipra_ring)
  have order := le_congr actual.eqSymm reference.eqSymm (rw_exponent_anti K (b*d) N hbd hn hGap)
  exact le_trans (mul_le_mul_left (N*unit r) order)
    (fraction_weight r K (succ d) d N hd (le_refl _) hN)

/-- The same rational lower bound persists under an arbitrary positive
horizontal rational step on the right. -/
theorem gap_survives_right_step (a b d D : PTm n)
    (hGap : Γ ⊢[PRAAx] le (succ d*b) (a*d)) :
    Γ ⊢[PRAAx] le (succ d*(b*D)) ((a*D+b)*d) :=
  le_congr (by ipra_ring) (by ipra_ring)
    (le_trans (mul_le_mul_right D hGap) (le_add_right ((a*d)*D) (b*d)))

private theorem actual_band (N d r : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le (unit (r*d)) N) :
    let j := r+stepsTo N one d r
    Γ ⊢[PRAAx] le (unit (j*d)) N ⋏ le N (unit (d*succ j)) := by
  intro j
  have beginning : Γ ⊢[PRAAx] le (PrincipalRegularizedCofinalTail.cutoff one d r) N :=
    le_congr ((one_mul _).eqTrans (congrAp2 powF (mul_comm d r) (.eqRefl two))).eqSymm (.eqRefl _) hN
  have band := final_band N one d r (le_refl one) hd beginning
  have exactN : Γ ⊢[PRAAx] quo N one ≐ N :=
    Division.quo_eq_mul (.eqRefl (succ zero)) (one_mul N).eqSymm
  exact .andI (le_congr (congrAp2 powF (mul_comm d j) (.eqRefl two)) exactN band.andE₁)
    (le_congr exactN (.eqRefl _) band.andE₂)

private theorem log_power_budget (B d r k : PTm n) (hB : Γ ⊢[PRAAx] le B (d*succ r)) :
    Γ ⊢[PRAAx] le (pw B k) (pw d k*unit (r*k)) := by
  have step := pw_le_pw k (RationalClosure.succ_le_two_pow (Γ := Γ) r)
  exact le_trans (pw_le_pw k hB)
    (le_congr (pw_mul_bases d (succ r) k).eqSymm
      (congrMul (.eqRefl _) (pw_pow two r k)) (mul_le_mul_left (pw d k) step))

/-- An arbitrary factor growing like a logarithm power is summable on
the common fixed-gap dyadic shells of the principal row. -/
theorem weighted_factor_bound_at_gap (z q K p N a b d u v den B k r : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) (hGap : Γ ⊢[PRAAx] le (succ d*b) (a*d))
    (hden : Γ ⊢[PRAAx] le one den)
    (hN : Γ ⊢[PRAAx] le (unit (r*stride k d)) N)
    (hB : Γ ⊢[PRAAx] le B (stride k d*succ r)) (hz : Γ ⊢[PRAAx] bounded z (pw B k) one) :
    Γ ⊢[PRAAx] bounded (qmul z (unitDirichletRow q K p N a b u v den))
      (pw (stride k d) k*num 17) (N*unit r) := by
  let J := r*succ k
  let C := pw (stride k d) k
  have height : Γ ⊢[PRAAx] le (unit (J*d)) N :=
    le_congr (congrAp2 powF (by unfold J stride; ipra_ring) (.eqRefl _)) (.eqRefl _) hN
  have hn := le_trans (unit_positive _) height
  have denPos (i : PTm n) : Γ ⊢[PRAAx] le one (N*unit i) := positive_product _ _ hn (unit_positive i)
  have hw := fraction_weight_at_gap J K a b d N hb hd hGap height
  have weight : Γ ⊢[PRAAx] bounded (weight K a b N) one (N*unit J) :=
    bounded_radius_mono _ _ _ _ _ (unit_positive K) (denPos J)
      (le_congr (mul_comm _ _) (one_mul _).eqSymm hw) (weight_bound K a b N)
  have phase := ComplexPhaseMagnitude.sample_bound_three p N u v den (.andI hn hden)
  have mask : Γ ⊢[PRAAx] bounded (unitSample q N) one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  have raw : Γ ⊢[PRAAx] bounded (unitDirichletRow q K p N a b u v den) (num 3) (N*unit J) :=
    bound_congr (.eqRefl _) ((one_mul _).eqTrans (one_mul _)) (.eqRefl _)
      (bounded_product_one_left (denPos J) mask (bounded_product_one_right (denPos J) weight phase))
  have small := bounded_product_one_left (denPos J) hz raw
  have exp : Γ ⊢[PRAAx] unit (r*k)*unit r ≐ unit J :=
    (pw_add two (r*k) r).eqSymm.eqTrans (congrAp2 powF (by unfold J; ipra_ring) (.eqRefl _))
  have cross : Γ ⊢[PRAAx] le ((pw B k*num 3)*(N*unit r)) ((C*num 17)*(N*unit J)) := by
    have pay := mul_le_mul_right (num 3*N*unit r) (log_power_budget B (stride k d) r k hB)
    have h : Γ ⊢[PRAAx] le ((pw B k*num 3)*(N*unit r)) ((C*num 3)*(N*unit J)) :=
      le_congr (by ipra_ring)
        ((show Γ ⊢[PRAAx] (C*unit (r*k))*(num 3*N*unit r) ≐ (C*num 3*N)*(unit (r*k)*unit r) by ipra_ring).eqTrans
          ((congrMul (.eqRefl _) exp).eqTrans (by ipra_ring))) pay
    exact le_trans h (mul_le_mul_right _ (mul_le_mul_left _ (le_of_eq_add (d := num 14) (by ipra_ring))))
  exact bounded_radius_mono _ _ _ _ _ (denPos J) (denPos r) cross small

theorem weighted_factor_bound (z q K p N a b u v den B k r : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hden : Γ ⊢[PRAAx] le one den)
    (hN : Γ ⊢[PRAAx] le (unit (r*stride k b)) N)
    (hB : Γ ⊢[PRAAx] le B (stride k b*succ r)) (hz : Γ ⊢[PRAAx] bounded z (pw B k) one) :
    Γ ⊢[PRAAx] bounded (qmul z (unitDirichletRow q K p N a b u v den))
      (pw (stride k b) k*num 17) (N*unit r) :=
  weighted_factor_bound_at_gap z q K p N a b b u v den B k r hb hb (mul_le_mul_right b ha) hden hN hB hz

theorem factors_at_shell_at_gap (q l K p a b g u v den N k j r : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g) (hGap : Γ ⊢[PRAAx] le (succ g*b) (a*g))
    (hden : Γ ⊢[PRAAx] le one den)
    (hj : Γ ⊢[PRAAx] le j k) (hN : Γ ⊢[PRAAx] le (unit (r*rate g k)) N) :
    let P := power (logSample l N) j
    let A := unitDirichletRow q K p N a b u v den
    Γ ⊢[PRAAx] bounded (qmul P A) (mass g k) (N*unit r) ⋏
      bounded (qmul P (qmul (logWeight l N) A)) (mass g k) (N*unit r) := by
  intro P A
  let d := rate g k
  let j₀ := r+stepsTo N one d r
  let B := d*succ j₀
  let L := logWeight l N
  have hd : Γ ⊢[PRAAx] le one d := positive_product _ _ (Common.one_le_succ _) hg
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ hd (Common.one_le_succ j₀)
  have hn := le_trans (unit_positive _) hN
  have band := actual_band N d r hd hN
  have powerBound : Γ ⊢[PRAAx] bounded P (pw B j) one :=
    bounded_power_integer _ B j (log_sample_bounded l N B hn band.andE₂)
  have dirichlet := bounded_radius_mono_one (pw_le_pw_exp hB (le_trans hj (le_succ_self _))) powerBound
  have logBound := log_weight_bound l N B band.andE₂
  have exp : Γ ⊢[PRAAx] le (pw B j*B) (pw B (succ k)) :=
    le_congr (pw_succ B j) (.eqRefl _) (pw_le_pw_exp hB (Order.succ_le_succ hj))
  have euler := bounded_radius_mono_one exp (bounded_product_one powerBound logBound)
  have pay : Γ ⊢[PRAAx] le (N*unit r) (N*unit j₀) := mul_le_mul_left N (unit_monotone (le_add_right _ _))
  have read (z : PTm n) (hz : Γ ⊢[PRAAx] bounded z (pw B (succ k)) one) :
      Γ ⊢[PRAAx] bounded (qmul z A) (mass g k) (N*unit r) :=
    bounded_radius_mono_den (positive_product _ _ hn (unit_positive r)) pay
      (weighted_factor_bound_at_gap z q K p N a b g u v den B (succ k) j₀ hb hg hGap hden band.andE₁ (le_refl _) hz)
  exact .andI (read P dirichlet)
    (bound_congr (qmul_associative P L A) (.eqRefl _) (.eqRefl _) (read (qmul P L) euler))

theorem factors_at_shell (q l K p a b u v den N k j r : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hden : Γ ⊢[PRAAx] le one den)
    (hj : Γ ⊢[PRAAx] le j k) (hN : Γ ⊢[PRAAx] le (unit (r*rate b k)) N) :
    let P := power (logSample l N) j
    let A := unitDirichletRow q K p N a b u v den
    Γ ⊢[PRAAx] bounded (qmul P A) (mass b k) (N*unit r) ⋏
      bounded (qmul P (qmul (logWeight l N) A)) (mass b k) (N*unit r) :=
  factors_at_shell_at_gap q l K p a b b u v den N k j r hb hb (mul_le_mul_right b ha) hden hj hN

theorem dyadic_factor_rows_at_gap (euler : Bool) (q l K p a b g u v den k j s : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g) (hGap : Γ ⊢[PRAAx] le (succ g*b) (a*g))
    (hden : Γ ⊢[PRAAx] le one den)
    (hj : Γ ⊢[PRAAx] le j k) (hs : Γ ⊢[PRAAx] le s k) :
    let x := orderData l j s (data q l K p a b u v den)
    Γ ⊢[PRAAx] rows (shiftBody (if euler then eulerOrderBody else dirichletOrderBody)) x (rate g k) (mass g k) := by
  intro x
  refine .allI (.allI (.impI ?_))
  let sh (z : PTm n) := Syn.shift (Syn.shift z)
  let r : PTm (n+2) := var (Fin.succ (0 : Fin (n+1)))
  let i : PTm (n+2) := var 0
  let N := succ i
  let D := cutoff (rate (sh g) (sh k)) r
  let Δ := le D N :: (Γ.map Fm.shift).map Fm.shift
  let X := data (sh q) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
  let y := orderData (sh l) (sh j) (sh s) X
  have pos : Δ ⊢[PRAAx] le one (sh b) := (Order.shift_one_le (Order.shift_one_le hb)).wk
  have posGap : Δ ⊢[PRAAx] le one (sh g) := (Order.shift_one_le (Order.shift_one_le hg)).wk
  have gap : Δ ⊢[PRAAx] le (succ (sh g)*sh b) (sh a*sh g) := by
    simpa only [sh,Syn.shift,PTm.subst_mul,PTm.subst_succ] using (Order.shift_le (Order.shift_le hGap)).wk
  have denPos : Δ ⊢[PRAAx] le one (sh den) := (Order.shift_one_le (Order.shift_one_le hden)).wk
  have top : Δ ⊢[PRAAx] le D N := Prf.hyp0
  have base (t : PTm (n+2)) (h : Δ ⊢[PRAAx] le t (sh k)) :=
    factors_at_shell_at_gap (sh q) (sh l) (sh K) (sh p) (sh a) (sh b) (sh g) (sh u) (sh v) (sh den) N (sh k) t r
      pos posGap gap denPos h top
  have point : Δ ⊢[PRAAx] bounded (inst2 (if euler then eulerOrderBody else dirichletOrderBody) N y)
      (mass (sh g) (sh k)) (N*unit r) := by
    cases euler
    · have h := (base (sh s) (Order.shift_le (Order.shift_le hs)).wk).andE₁
      have read := weighted_dirichlet_body_at (Γ := Δ) (sh q) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v)
        (sh den) (sh j) (sh s) N
      exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) h
    · have h := (base (sh j) (Order.shift_le (Order.shift_le hj)).wk).andE₂
      have read := weighted_euler_body_at (Γ := Δ) (sh q) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v)
        (sh den) (sh j) (sh s) N
      exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) h
  simpa only [x,y,X,N,D,i,r,Δ,sh,Syn.shift,inst2_shiftBody,subst_data,subst_orderData,subst_cutoff,
    subst_rate,subst_mass,subst_unit,Syn.subst_var,PTm.subst_succ,PTm.subst_mul] using point

theorem dyadic_factor_rows (euler : Bool) (q l K p a b u v den k j s : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hden : Γ ⊢[PRAAx] le one den)
    (hj : Γ ⊢[PRAAx] le j k) (hs : Γ ⊢[PRAAx] le s k) :
    let x := orderData l j s (data q l K p a b u v den)
    Γ ⊢[PRAAx] rows (shiftBody (if euler then eulerOrderBody else dirichletOrderBody)) x (rate b k) (mass b k) :=
  dyadic_factor_rows_at_gap euler q l K p a b b u v den k j s hb hb (mul_le_mul_right b ha) hden hj hs

/-- Uniform fixed-gap finite tail for either weighted principal factor. -/
theorem weighted_tail_at_gap (euler : Bool) (q l K p a b g u v den k j s M r : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g) (hGap : Γ ⊢[PRAAx] le (succ g*b) (a*g))
    (hden : Γ ⊢[PRAAx] le one den)
    (hj : Γ ⊢[PRAAx] le j k) (hs : Γ ⊢[PRAAx] le s k) (hm : Γ ⊢[PRAAx] le (cutoff (rate g k) r) M) :
    let x := orderData l j s (data q l K p a b u v den)
    let w := shiftBody (if euler then eulerOrderBody else dirichletOrderBody)
    Γ ⊢[PRAAx] distanceBounded (sum w M x) (sum w (cutoff (rate g k) r) x)
      (two*(mass g k*rate g k)) (unit r) :=
  finite_tail_linear _ _ _ _ M r (positive_product _ _ (Common.one_le_succ _) hg) hm
    (dyadic_factor_rows_at_gap euler q l K p a b g u v den k j s hb hg hGap hden hj hs)

theorem weighted_tail (euler : Bool) (q l K p a b u v den k j s M r : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hden : Γ ⊢[PRAAx] le one den)
    (hj : Γ ⊢[PRAAx] le j k) (hs : Γ ⊢[PRAAx] le s k) (hm : Γ ⊢[PRAAx] le (cutoff (rate b k) r) M) :
    let x := orderData l j s (data q l K p a b u v den)
    let w := shiftBody (if euler then eulerOrderBody else dirichletOrderBody)
    Γ ⊢[PRAAx] distanceBounded (sum w M x) (sum w (cutoff (rate b k) r) x)
      (two*(mass b k*rate b k)) (unit r) :=
  weighted_tail_at_gap euler q l K p a b b u v den k j s M r hb hb (mul_le_mul_right b ha) hden hj hs hm

/-- The fixed-gap tail pays for replacing the rectangle by its exact
finite hyperbolic cutoff at any pair of logarithmic orders. -/
theorem rectangular_near_hyperbola (q l K p a b u v den k j s X E : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hden : Γ ⊢[PRAAx] le one den)
    (hj : Γ ⊢[PRAAx] le j k) (hs : Γ ⊢[PRAAx] le s k) (hE : Γ ⊢[PRAAx] le one E)
    (hX : Γ ⊢[PRAAx] le (thresholdAt (rate b k) (mass b k) (mass b k) E) X) :
    let x := orderData l j s (data q l K p a b u v den)
    Γ ⊢[PRAAx] distanceBounded (rectangularProduct eulerOrderBody dirichletOrderBody X x)
      (hyperbolicProduct eulerOrderBody dirichletOrderBody X x) two E :=
  rectangular_at_hyperbola_at eulerOrderBody dirichletOrderBody X _ (rate b k) (mass b k) (mass b k) E
    (positive_product _ _ (Common.one_le_succ _) hb)
    (dyadic_factor_rows true q l K p a b u v den k j s hb ha hden hj hs)
    (dyadic_factor_rows false q l K p a b u v den k j s hb ha hden hj hs) hE hX

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightVaryingLogTail

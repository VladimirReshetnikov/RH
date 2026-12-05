import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightVaryingMomentName

/-! The original principal logarithmic prefix agrees asymptotically with
its actual raw Euler product at the same variable strictly right point. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightVaryingMomentProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open GaussianRationalHorner (qmul qzero qmul_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (power_zero bound_congr qone)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same distance_symmetric)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRootAdequacySchedule (binary_power_budget)
open GaussianDyadicRowTail (rows cutoff subst_cutoff)
open GaussianDyadicPrefixBounds (any_pair_linear capLinear)
open GaussianDyadicHyperbolaTail (thresholdAt rectangular_at_hyperbola_at)
open RetainedGaussianHyperbolaTail (rectangularProduct hyperbolicProduct)
open RetainedVaryingEulerLogTail (rate mass subst_rate subst_mass)
open RetainedVaryingEulerLogCutoff (subst_orderData)
open RetainedVaryingEulerCutoff (cutoffClocks)
open RetainedVaryingEulerCutoffClock (cutoffClock clock_accepts_floor cutoff_clock_valid)
open PrincipalRightVaryingConvolution (data subst_data eulerBody dirichletBody dirichlet_prefix_eq
  euler_body_at dirichlet_body_at weighted_euler_body_at)
open PrincipalRightVaryingConvolutionEstimate
  (rowBudget logarithmic_prefix_eq hyperbolic_near_logarithmic_prefix)
open PrincipalRightVaryingLogTail (factors_at_shell)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open PrincipalRightVaryingMomentName (momentCutoff momentClock nameF input prefix_against_name)
open PrimeRemainderPrincipalPrefixStep (logHead)
open PrincipalTaylorCommonRowError (rawHead)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem dyadic_rows (euler : Bool) (q K p a b u v den : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] rows (shiftBody (if euler then eulerBody else dirichletBody))
      (data q p K p a b u v den) (rate b zero) (mass b zero) := by
  refine .allI (.allI (.impI ?_))
  let sh (z : PTm n) := Syn.shift (Syn.shift z)
  let r : PTm (n+2) := var (Fin.succ (0 : Fin (n+1)))
  let i : PTm (n+2) := var 0
  let N := succ i
  let D := cutoff (rate (sh b) zero) r
  let Δ := le D N :: (Γ.map Fm.shift).map Fm.shift
  let x := data (sh q) (sh p) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
  have hD : Δ ⊢[PRAAx] le D N := Prf.hyp0
  have caps := factors_at_shell (sh q) (sh p) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) N
    zero zero r (Order.shift_one_le (Order.shift_one_le hb)).wk (Order.shift_lt (Order.shift_lt ha)).wk
    (Order.shift_one_le (Order.shift_one_le hden)).wk (le_refl zero) hD
  have drop (z w : PTm (n+2)) (canonical : Δ ⊢[PRAAx] GaussianRationalHorner.canonical w) :
      Δ ⊢[PRAAx] qmul (GaussianRationalReciprocal.power z zero) w ≐ w :=
    (qmul_congr (power_zero z) (.eqRefl w)).eqTrans ((qmul_commutative qone w).eqTrans (qmul_one_right w canonical))
  have result : Δ ⊢[PRAAx] bounded (inst2 (if euler then eulerBody else dirichletBody) N x)
      (mass (sh b) zero) (N*unit r) := by
    cases euler
    · have read := dirichlet_body_at (Γ := Δ) (sh q) (sh p) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) N
      exact bound_congr ((drop _ _ (qmul_canonical _ _)).eqTrans read.eqSymm) (.eqRefl _) (.eqRefl _) caps.andE₁
    · have read := euler_body_at (Γ := Δ) (sh q) (sh p) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) N
      exact bound_congr ((drop _ _ (qmul_canonical _ _)).eqTrans read.eqSymm) (.eqRefl _) (.eqRefl _) caps.andE₂
  simpa only [x,N,D,i,r,Δ,sh,Syn.shift,inst2_shiftBody,subst_data,subst_cutoff,subst_rate,subst_mass,
    subst_unit,Syn.subst_var,PTm.subst_zero,PTm.subst_succ,PTm.subst_mul] using result

/-- At order zero, the original weighted Euler prefix has the exact
unweighted Euler product rows. -/
theorem euler_prefix_zero (q K p a b u v den X : PTm n) :
    Γ ⊢[PRAAx] eulerPrefix q p K p a b u v den X zero ≐
      sum (shiftBody eulerBody) X (data q p K p a b u v den) := by
  unfold eulerPrefix
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  refine .allI (.impI ?_)
  let sh (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X)::Γ.map Fm.shift
  let N := succ i
  have left := weighted_euler_body_at (Γ := Δ) (sh q) (sh p) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) zero zero N
  have right := euler_body_at (Γ := Δ) (sh q) (sh p) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) N
  have eq := left.eqTrans ((qmul_congr (power_zero _) (.eqRefl _)).eqTrans ((qmul_commutative qone _).eqTrans ((qmul_one_right _ (qmul_canonical _ _)).eqTrans right.eqSymm)))
  simpa only [i,Δ,N,sh,Syn.shift,subst_data,subst_orderData,PTm.subst_zero,inst2_shiftBody] using eq

/-- A fixed-gap norm bound for the actual unregularized raw principal
prefix, independent of the terminal cutoff and the two clocks. -/
def rawCap (b : PTm n) : PTm n := two*capLinear (mass b zero) (rate b zero)

theorem raw_head_bound (q K p a b u v den X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (rawHead X q K p a b u v den) (rawCap b) one := by
  let f := shiftBody dirichletBody
  let x := data q p K p a b u v den
  have ratePos : Γ ⊢[PRAAx] le one (rate b zero) := positive_product _ _ (Common.one_le_succ _) hb
  have dist := any_pair_linear f x (rate b zero) (mass b zero) X zero ratePos
    (dyadic_rows false q K p a b u v den hb ha hden)
  have z : Γ ⊢[PRAAx] distanceBounded (sum f X x) qzero (rawCap b) one :=
    distance_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_zero f x) (.eqRefl _) (.eqRefl _) dist
  exact bound_congr ((qsub_zero_right _ (sum_canonical f X x)).eqTrans (dirichlet_prefix_eq q p K p a b u v den X hq))
    (.eqRefl _) (.eqRefl _) z

private def phaseCost (X : PTm n) : PTm n := X*(succ X*(binaryLength X*num 316)+num 12*succ X)

/-- A common lower bound on the phase and logarithm clock sufficient to
pay the finite log-convolution error at cutoff X. -/
def phaseClock (r X : PTm n) : PTm n := r+binaryLength (phaseCost X)

/-- Common retained precision sufficient to replace the actual Euler
prefix by a sample of its primitive-recursive name in the product. -/
def namePrecision (r b : PTm n) : PTm n := r+binaryLength (rawCap b)

/-- A simultaneous finite cutoff for rectangle regrouping and comparison
to the ordinary zeroth Euler moment name. -/
def sourceCutoff (r b : PTm n) : PTm n :=
  maximum (thresholdAt (rate b zero) (mass b zero) (mass b zero) (unit r)) (momentCutoff (namePrecision r b) b zero)

private theorem pay_phase {z w : PTm n} (r p X : PTm n) (hp : Γ ⊢[PRAAx] le (phaseClock r X) p)
    (h : Γ ⊢[PRAAx] distanceBounded z w (X*rowBudget X (binaryLength X) p p) (unit p*unit p)) :
    Γ ⊢[PRAAx] distanceBounded z w one (unit r) := by
  have hpay := le_trans (binary_power_budget (Γ := Γ) (phaseCost X) r) (unit_monotone hp)
  have mul := mul_le_mul_right (unit p) hpay
  have width : Γ ⊢[PRAAx] X*rowBudget X (binaryLength X) p p*unit r ≐ (phaseCost X*unit r)*unit p := by
    unfold rowBudget phaseCost
    ipra_ring
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (unit_positive p) (unit_positive p)) (unit_positive r)
    (le_congr width.eqSymm (one_mul _).eqSymm mul) h

/-- The original raw principal value multiplied by the literal Euler
prefix approximates the original positive logarithmic prefix. -/
theorem prefix_product_against_logHead (r q K p a b u v den X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hden : Γ ⊢[PRAAx] le one den)
    (hX : Γ ⊢[PRAAx] le (thresholdAt (rate b zero) (mass b zero) (mass b zero) (unit r)) X)
    (hp : Γ ⊢[PRAAx] le (phaseClock r X) p)
    (hK : Γ ⊢[PRAAx] cutoffClocks X K p a b u v den) :
    Γ ⊢[PRAAx] distanceBounded (qmul (eulerPrefix q p K p a b u v den X zero) (rawHead X q K p a b u v den))
      (logHead X q K p a b u v den) (num 3) (unit r) := by
  let x := data q p K p a b u v den
  have hR := unit_positive (Γ := Γ) r
  have ratePos : Γ ⊢[PRAAx] le one (rate b zero) := positive_product _ _ (Common.one_le_succ _) hb
  have rect := rectangular_at_hyperbola_at eulerBody dirichletBody X x (rate b zero) (mass b zero) (mass b zero)
    (unit r) ratePos (dyadic_rows true q K p a b u v den hb ha hden) (dyadic_rows false q K p a b u v den hb ha hden) hR hX
  have hyp := pay_phase r p X hp (hyperbolic_near_logarithmic_prefix q p K p a b u v den X (binaryLength X)
    hq hb (le_of_lt ha) hden hK (binary_length_correct X).andE₁)
  have read : Γ ⊢[PRAAx] rectangularProduct eulerBody dirichletBody X x ≐
      qmul (eulerPrefix q p K p a b u v den X zero) (rawHead X q K p a b u v den) :=
    qmul_congr (euler_prefix_zero q K p a b u v den X).eqSymm (dirichlet_prefix_eq q p K p a b u v den X hq)
  exact distance_congr read (logarithmic_prefix_eq q K p a b u v den X hq) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hR rect hyp)

/-- Choose the common actual cutoff and clocks independently of the
original clocks and cutoff used in the name, and take a later sample of the
ordinary principal Euler moment name. -/
theorem named_product_against_logHead (r s q K p a b u v den X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hden : Γ ⊢[PRAAx] le one den) (hs : Γ ⊢[PRAAx] le (namePrecision r b) s)
    (hX : Γ ⊢[PRAAx] le (sourceCutoff r b) X)
    (hp : Γ ⊢[PRAAx] le (phaseClock r X) p)
    (hl : Γ ⊢[PRAAx] le (momentClock (namePrecision r b) b zero) p)
    (hk : Γ ⊢[PRAAx] le (momentClock (namePrecision r b) b zero) K)
    (hK : Γ ⊢[PRAAx] cutoffClocks X K p a b u v den) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (ap2 nameF s (input q a b u v den zero)) (rawHead X q K p a b u v den))
      (logHead X q K p a b u v den) (num 4) (unit r) := by
  let c := namePrecision r b
  let R := rawHead X q K p a b u v den
  let E := eulerPrefix q p K p a b u v den X zero
  let N := ap2 nameF s (input q a b u v den zero)
  have later := prefix_against_name c s q p K p a b u v den X zero hb ha hden hs
    (le_trans (maximum_right _ _) hX) hl hk hl
  have repr := distance_mul_left_one (unit_positive c) (raw_head_bound q K p a b u v den X hq hb ha hden) later
  have paid := distance_radius_mono _ _ _ _ one (unit r) (unit_positive c) (unit_positive r)
    (le_congr (congrMul (Common.mul_one_right _) (.eqRefl _)).eqSymm (one_mul _).eqSymm
      (binary_power_budget (rawCap b) r)) repr
  have move := distance_congr (qmul_commutative R N) (qmul_commutative R E) (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ (unit_positive r) paid)
  have finite := prefix_product_against_logHead r q K p a b u v den X hq hb ha hden
    (le_trans (maximum_left _ _) hX) hp hK
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive r) move finite)

/-- The product comparison accepts a prescribed common cutoff, with
any extra phase and root floors required by the original source. -/
theorem named_product_at_computed_clocks (r s q a b u v den X phaseFloor rootFloor : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hden : Γ ⊢[PRAAx] le one den) (hs : Γ ⊢[PRAAx] le (namePrecision r b) s)
    (hX : Γ ⊢[PRAAx] le (sourceCutoff r b) X) :
    let c := momentClock (namePrecision r b) b zero
    let p := maximum (maximum (phaseClock r X) c) phaseFloor
    let K := cutoffClock X (maximum c rootFloor) p a b u v den
    Γ ⊢[PRAAx] distanceBounded
      (qmul (ap2 nameF s (input q a b u v den zero)) (rawHead X q K p a b u v den))
      (logHead X q K p a b u v den) (num 4) (unit r) := by
  intro c p K
  exact named_product_against_logHead r s q K p a b u v den X hq hb ha hden hs hX
    (le_trans (maximum_left _ _) (maximum_left _ _)) (le_trans (maximum_right _ _) (maximum_left _ _))
    (le_trans (maximum_left _ _) (clock_accepts_floor X _ p a b u v den)) (cutoff_clock_valid X _ p a b u v den)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightVaryingMomentProduct

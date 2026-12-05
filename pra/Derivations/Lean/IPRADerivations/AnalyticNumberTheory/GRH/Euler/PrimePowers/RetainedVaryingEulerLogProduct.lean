import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogHead
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogTail
import IPRADerivations.DiophantineNumberTheory.KroneckerBinomialTail

/-! Return from the original hyperbolic cutoff to the binomial sum of the
two separate sampled Dirichlet heads. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogProduct

open_ipra
open LeanProofs.IPRA (shiftBody)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb congrGb)
open LeanProofs.IPRA.DiophantineNumberTheory.KroneckerBinomialTail (binom_term)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive bounded_radius_mono_one)
open GaussianRationalHorner (qmul subst_qmul positive_product)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalNaturalScale (natScale naturalPoint subst_natScale natScale_as_product)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRootSchedule (subst_binaryLength)
open GaussianDyadicRowTail (subst_cutoff)
open GaussianDyadicPrefixBounds (subst_cap)
open GaussianDyadicHyperbolaTail (thresholdAt splitAt highScaleAt lowScaleAt)
open RetainedGaussianHyperbolaTail (rectangularProduct hyperbolicProduct)
open RetainedPrimePowerEulerLine (source subst_source)
open RetainedVaryingEulerCutoff (data subst_data cutoffClocks)
open RetainedVaryingEulerLogCutoff (readOrder subst_readOrder orderInput subst_orderInput orderData order_input_at
  eulerOrderBody dirichletOrderBody cutoffData subst_cutoffData)
open RetainedVaryingEulerLogOrderSum (hyperbolaOrderBody hyperbola_order_at hyperbola_order_value)
open RawCharacterDyadicRate (gap subst_gap)
open RetainedVaryingEulerLogTail (rate mass subst_rate subst_mass rectangular_near_hyperbola_at_gap)
open RetainedVaryingEulerLogHead (momentBudget hyperbolas_near_log_head)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rectangularOrder (r X z : PTm n) : PTm n :=
  natScale (gb (readOrder z) r) (rectangularProduct eulerOrderBody dirichletOrderBody X (orderInput r z))

ipra_subst rectangularOrder [subst_natScale,subst_readOrder,rectangularProduct,subst_qmul,subst_sum,subst_orderInput]

def rectangularOrderBody : PTm 2 := rectangularOrder (var 0) (fstT (var 1)) (sndT (var 1))

theorem rectangular_order_at (r X z : PTm n) :
    Γ ⊢[PRAAx] inst2 rectangularOrderBody r (pairT X z) ≐ rectangularOrder r X z := by
  simp only [rectangularOrderBody,inst2,subst_rectangularOrder,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (rectangularOrder (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl r,fst_pair X z,snd_pair X z] using [subst_rectangularOrder]

theorem rectangular_order_value (l k x X r : PTm n) :
    Γ ⊢[PRAAx] rectangularOrder r X (cutoffData l k x) ≐
      natScale (gb k r) (rectangularProduct eulerOrderBody dirichletOrderBody X (orderData l r (monus k r) x)) := by
  have hk : Γ ⊢[PRAAx] readOrder (cutoffData l k x) ≐ k :=
    (congrSnd (fst_pair (pairT l k) x)).eqTrans (snd_pair l k)
  have products : Γ ⊢[PRAAx] rectangularProduct eulerOrderBody dirichletOrderBody X (orderInput r (cutoffData l k x)) ≐
      rectangularProduct eulerOrderBody dirichletOrderBody X (orderData l r (monus k r) x) := by
    ipra_congr (rectangularProduct eulerOrderBody dirichletOrderBody (var 0) (var 1) : PTm 2)
      with [.eqRefl X,order_input_at l k x r] using [rectangularProduct,subst_qmul,subst_sum]
  unfold rectangularOrder
  ipra_congr (natScale (var 0) (var 1) : PTm 2) with [congrGb hk (.eqRefl r),products] using [subst_natScale]

private theorem binomial_le (k r : PTm n) (hr : Γ ⊢[PRAAx] le r k) :
    Γ ⊢[PRAAx] le (gb k r) (unit k) := by
  have weight : Γ ⊢[PRAAx] gb k r*pw one r*pw one (monus k r) ≐ gb k r :=
    (congrMul ((congrMul (.eqRefl _) (LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base r)).eqTrans (Common.mul_one_right _))
      (LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base (monus k r))).eqTrans (Common.mul_one_right _)
  have twos : Γ ⊢[PRAAx] pw (one+one) k ≐ unit k :=
    congrAp2 powF (.eqRefl k) (by ipra_ring)
  exact le_congr weight twos (binom_term one one hr)

theorem binomial_radius (k r : PTm n) (hr : Γ ⊢[PRAAx] le r k) :
    Γ ⊢[PRAAx] bounded (naturalPoint (gb k r)) (unit k) one :=
  bounded_radius_mono_one (binomial_le k r hr)
    (bound_congr (fraction_is_radius_point (gb k r) one (le_refl one)).eqSymm (.eqRefl _) (.eqRefl _)
      (radius_bounded (gb k r) one (le_refl one)))

/-- A single threshold controls the original rectangular versus
hyperbolic truncation error at every numerical order of the binomial sum. -/
def commonThreshold (b k E : PTm n) : PTm n :=
  thresholdAt (rate b k) (mass b k) (mass b k) E

ipra_subst commonThreshold [thresholdAt,splitAt,highScaleAt,lowScaleAt,subst_cutoff,subst_cap,
  subst_binaryLength,subst_rate,subst_mass,PTm.subst_num,two,one,PTm.subst_succ,PTm.subst_zero]

theorem rectangular_orders_near_hyperbolas_at_gap (q o c l K p a b g u v den X k E : PTm n)
    (hs : Γ ⊢[PRAAx] source q o c p den) (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g) (hgap : Γ ⊢[PRAAx] gap g a b)
    (hE : Γ ⊢[PRAAx] le one E) (hX : Γ ⊢[PRAAx] le (commonThreshold g k E) X) :
    let z := pairT X (cutoffData l k (data q o c l K p a b u v den))
    Γ ⊢[PRAAx] distanceBounded (sum rectangularOrderBody (succ k) z) (sum hyperbolaOrderBody (succ k) z)
      (succ k*(unit k*two)) E := by
  intro z
  have rows : Γ ⊢[PRAAx] termsDistance rectangularOrderBody hyperbolaOrderBody (succ k) z z (unit k*two) E := by
    refine .allI (.impI ?_)
    simp only [z,Syn.shift,subst_pairT,subst_cutoffData,subst_data,subst_unit,two,
      PTm.subst_succ,PTm.subst_zero,PTm.subst_mul]
    let sh (w : PTm n) := Syn.shift w
    let r : PTm (n+1) := var 0
    let Δ := Γ.map Fm.shift
    let Ω := lt r (succ (sh k)) :: Δ
    let x' := data (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
    let z' := cutoffData (sh l) (sh k) x'
    have hs' : Δ ⊢[PRAAx] source (sh q) (sh o) (sh c) (sh p) (sh den) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using hs.shift
    have hX' : Δ ⊢[PRAAx] le (commonThreshold (sh g) (sh k) (sh E)) (sh X) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_commonThreshold] using hX.shift
    have order : Ω ⊢[PRAAx] le r (sh k) := Order.le_of_lt_succ Prf.hyp0
    have e : Ω ⊢[PRAAx] le one (sh E) := (Order.shift_one_le hE).wk
    have gap' : Δ ⊢[PRAAx] gap (sh g) (sh a) (sh b) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_gap] using hgap.shift
    have plain := rectangular_near_hyperbola_at_gap (Γ := Ω) (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b)
      (sh g) (sh u) (sh v) (sh den) (sh k) r (sh X) (sh E) hs'.wk (Order.shift_one_le hb).wk
      (Order.shift_one_le hg).wk gap'.wk order e hX'.wk
    have left := (rectangular_order_at (Γ := Ω) r (sh X) z').eqTrans
      ((rectangular_order_value (sh l) (sh k) x' (sh X) r).eqTrans (natScale_as_product _ _))
    have right := (hyperbola_order_at (Γ := Ω) r (sh X) z').eqTrans
      ((hyperbola_order_value (sh l) (sh k) x' (sh X) r).eqTrans (natScale_as_product _ _))
    exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one e (binomial_radius (sh k) r order) plain)
  exact sum_distance rectangularOrderBody hyperbolaOrderBody (succ k) z z (unit k*two) E hE rows

theorem rectangular_orders_near_hyperbolas (q o c l K p a b u v den X k E : PTm n)
    (hs : Γ ⊢[PRAAx] source q o c p den) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hE : Γ ⊢[PRAAx] le one E) (hX : Γ ⊢[PRAAx] le (commonThreshold b k E) X) :
    let z := pairT X (cutoffData l k (data q o c l K p a b u v den))
    Γ ⊢[PRAAx] distanceBounded (sum rectangularOrderBody (succ k) z) (sum hyperbolaOrderBody (succ k) z)
      (succ k*(unit k*two)) E := by
  have hgap : Γ ⊢[PRAAx] gap b a b :=
    .andI (le_trans (le_succ_self b) ha) (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))
  exact rectangular_orders_near_hyperbolas_at_gap q o c l K p a b b u v den X k E hs hb hb hgap hE hX

/-- The finite binomial sum of the two actual sampled heads approximates
the next log-weighted Dirichlet sample, with both truncation and row error. -/
theorem rectangular_orders_near_log_head (q o c l K p a b u v den X B k E : PTm n)
    (hs : Γ ⊢[PRAAx] source q o c p den) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hc : Γ ⊢[PRAAx] le (CharacterRootPhaseCutoffs.phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] cutoffClocks X K p a b u v den)
    (hB : Γ ⊢[PRAAx] le X (unit B)) (hE : Γ ⊢[PRAAx] le one E)
    (hX : Γ ⊢[PRAAx] le (commonThreshold b k E) X) :
    let D := unit l*(unit p*unit l)
    let z := pairT X (cutoffData l k (data q o c l K p a b u v den))
    let w := RawCharacterFractionalLogWeight.data q o c K p l a b u v den (succ k)
    Γ ⊢[PRAAx] distanceBounded (sum rectangularOrderBody (succ k) z)
      (sum RawCharacterFractionalLogWeight.body X w)
      ((succ k*(unit k*two))*D+(X*momentBudget X B l p k)*E) (E*D) := by
  intro D z w
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (unit_positive l)
    (positive_product _ _ (unit_positive p) (unit_positive l))
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hE hD
    (rectangular_orders_near_hyperbolas q o c l K p a b u v den X k E hs hb ha hE hX)
    (hyperbolas_near_log_head q o c l K p a b u v den X B k hs hb hc hK hB)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogProduct

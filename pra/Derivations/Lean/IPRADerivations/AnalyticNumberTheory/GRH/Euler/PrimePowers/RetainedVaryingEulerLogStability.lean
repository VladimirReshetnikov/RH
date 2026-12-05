import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogRecurrence
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalLogNameBounds

/-! Bound the effect of changing the original finite Euler factors in
the lower-order part of the named logarithm recurrence. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogStability

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalRiemannRefinement (termsDistance subst_termsDistance term_distance_at sum_distance)
open RawCharacterFractionalLogNameBounds (radius subst_radius name_bound_through)
open RetainedVaryingEulerCutoff (eulerBody)
open RetainedVaryingEulerLogCutoff (eulerOrderBody orderData subst_orderData cutoffData subst_cutoffData weighted_body_at)
open RetainedVaryingEulerLogProduct (binomial_radius)
open RetainedVaryingEulerLogRecurrence (nameData subst_nameData namedOrderBody named_order_at named_order_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Store the finite Euler head's own order and omit the complementary
Dirichlet order. Its original sampling data and cutoff stay fixed. -/
def eulerHead (r X l x : PTm n) : PTm n :=
  sum (shiftBody eulerOrderBody) X (orderData l r zero x)

ipra_subst eulerHead [subst_sum,subst_orderData,PTm.subst_zero]

theorem complementary_order_irrelevant (r t X l x : PTm n) :
    Γ ⊢[PRAAx] sum (shiftBody eulerOrderBody) X (orderData l r t x) ≐ eulerHead r X l x := by
  unfold eulerHead
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift,subst_orderData,PTm.subst_zero,inst2_shiftBody]
  let sh (w : PTm n) := Syn.shift w
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X) :: Γ.map Fm.shift
  exact (weighted_body_at (Γ := Δ) true eulerBody (sh l) (sh r) (sh t) (sh x) (succ i)).eqTrans
    (weighted_body_at true eulerBody (sh l) (sh r) zero (sh x) (succ i)).eqSymm

def eulerHeadData (X l x : PTm n) : PTm n := pairT X (pairT l x)

ipra_subst eulerHeadData [subst_pairT]

def eulerHeadBody : PTm 2 :=
  let z := var 1
  eulerHead (var 0) (fstT z) (fstT (sndT z)) (sndT (sndT z))

theorem euler_head_at (X l x r : PTm n) :
    Γ ⊢[PRAAx] inst2 eulerHeadBody r (eulerHeadData X l x) ≐ eulerHead r X l x := by
  let z := eulerHeadData X l x
  have first : Γ ⊢[PRAAx] fstT z ≐ X := fst_pair X (pairT l x)
  have tail : Γ ⊢[PRAAx] sndT z ≐ pairT l x := snd_pair X (pairT l x)
  change Γ ⊢[PRAAx] Syn.subst ![r,z] eulerHeadBody ≐ _
  simp only [eulerHeadBody,subst_eulerHead,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (eulerHead (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl r,first,(congrFst tail).eqTrans (fst_pair l x),(congrSnd tail).eqTrans (snd_pair l x)]
    using [subst_eulerHead]

private theorem named_order_as_euler_head (s q o a b u v den k r X l x : PTm n) :
    let z := cutoffData l k x
    let d := nameData s q o a b u v den
    let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den (monus k r))
    Γ ⊢[PRAAx] inst2 namedOrderBody r (pairT X (pairT z d)) ≐
      qmul (naturalPoint (gb k r)) (qmul U (eulerHead r X l x)) := by
  intro z d U
  let H := sum (shiftBody eulerOrderBody) X (orderData l r (monus k r) x)
  have head : Γ ⊢[PRAAx] qmul H U ≐ qmul U (eulerHead r X l x) :=
    (qmul_commutative H U).eqTrans (qmul_congr (.eqRefl _) (complementary_order_irrelevant r (monus k r) X l x))
  exact (named_order_at (Γ := Γ) r X z d).eqTrans
    ((named_order_value l k x X r s q o a b u v den).eqTrans
      ((natScale_as_product _ _).eqTrans (qmul_congr (.eqRefl _) head)))

def lowerError (b k A : PTm n) : PTm n := unit k*(radius k b*A)

ipra_subst lowerError [subst_unit,subst_radius]

/-- A uniform error in the lower Euler heads changes the lower-order
part of the triangular recurrence by a controlled amount. The names
and their ordinals are identical at both finite cutoffs. -/
theorem lower_fold_distance (s q o a b u v den k X Y l m x y A E : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] termsDistance eulerHeadBody eulerHeadBody k (eulerHeadData X l x) (eulerHeadData Y m y) A E) :
    let d := nameData s q o a b u v den
    let z := pairT X (pairT (cutoffData l k x) d)
    let w := pairT Y (pairT (cutoffData m k y) d)
    Γ ⊢[PRAAx] distanceBounded (sum namedOrderBody k z) (sum namedOrderBody k w) (k*lowerError b k A) E := by
  intro d z w
  refine sum_distance namedOrderBody namedOrderBody k z w (lowerError b k A) E hE (.allI (.impI ?_))
  simp only [z,w,d,Syn.shift,subst_pairT,subst_cutoffData,subst_nameData,subst_lowerError]
  let sh (v : PTm n) := Syn.shift v
  let Δ := Γ.map Fm.shift
  let r : PTm (n+1) := var 0
  let Ω := lt r (sh k) :: Δ
  have src : Ω ⊢[PRAAx] RawCharacterFractionalLogName.source (sh q) (sh o) (sh a) (sh b) (sh den) := by
    simpa only [sh,Δ,Fm.shift,Syn.shift,RawCharacterFractionalLogName.subst_source] using hs.shift.wk
  have comparisons : Δ ⊢[PRAAx] termsDistance eulerHeadBody eulerHeadBody (sh k)
      (eulerHeadData (sh X) (sh l) (sh x)) (eulerHeadData (sh Y) (sh m) (sh y)) (sh A) (sh E) := by
    simpa only [sh,Δ,Fm.shift,Syn.shift,subst_termsDistance,subst_eulerHeadData] using h.shift
  have hr : Ω ⊢[PRAAx] lt r (sh k) := Prf.hyp0
  have iE : Ω ⊢[PRAAx] le one (sh E) := (Order.shift_one_le hE).wk
  have heads := term_distance_at eulerHeadBody eulerHeadBody (sh k) _ _ (sh A) (sh E) r comparisons.wk hr
  have euler := distance_congr (euler_head_at (sh X) (sh l) (sh x) r) (euler_head_at (sh Y) (sh m) (sh y) r)
    (.eqRefl _) (.eqRefl _) heads
  have U := name_bound_through (sh s) (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den)
    (monus (sh k) r) (sh k) src (Common.monus_le_self _ _)
  have bin := binomial_radius (sh k) r (le_trans (le_succ_self r) hr)
  have weighted := distance_mul_left_one iE bin (distance_mul_left_one iE U euler)
  exact distance_congr
    (named_order_as_euler_head (sh s) (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den)
      (sh k) r (sh X) (sh l) (sh x)).eqSymm
    (named_order_as_euler_head (sh s) (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den)
      (sh k) r (sh Y) (sh m) (sh y)).eqSymm (.eqRefl _) (.eqRefl _) weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogStability

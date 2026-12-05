import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianDyadicPrefixBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedGaussianHyperbolaTail
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule

/-! Rectangular truncation of a Dirichlet convolution under dyadic row
bounds. All estimates use the original positive divisor and its actual
complementary cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianDyadicHyperbolaTail

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis
open GaussianDyadicRowTail (rows subst_rows cutoff subst_cutoff row_at finite_tail)
open GaussianDyadicPrefixBounds (any_pair after_cutoff cap subst_cap entry_bound)
open RetainedGaussianHyperbolaTail (rectangularProduct hyperbolicProduct gapBody gapData subst_gapData gap_row gap_as_difference)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (positive_product qzero)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalDistanceOrder (distance_triangle_same distance_radius_mono)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianScalarExponentialProductTail (sum_bound termsBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem gap_point (a b : PTm 2) (X x rate A B r i : PTm n)
    (hr : Γ ⊢[PRAAx] le one rate) (ha : Γ ⊢[PRAAx] rows (shiftBody a) x rate A)
    (hb : Γ ⊢[PRAAx] rows (shiftBody b) x rate B) (hi : Γ ⊢[PRAAx] le (cutoff rate r) (succ i)) :
    Γ ⊢[PRAAx] bounded (inst2 (gapBody a b) i (gapData b X x)) (A*(two*cap B rate)) (succ i*unit r) := by
  have left := row_at (shiftBody a) x rate A r i ha hi
  rw [inst2_shiftBody] at left
  have right := any_pair (shiftBody b) x rate B X (quo X (succ i)) hr hb
  have pos := positive_product (Γ := Γ) _ _ (Common.one_le_succ i) (unit_positive r)
  exact bound_congr (gap_row a b X x i).eqSymm (.eqRefl _) (Common.mul_one_right _)
    (distance_mul_left pos (le_refl one) left right)

private theorem gap_rows (a b : PTm 2) (X x rate A B : PTm n)
    (hr : Γ ⊢[PRAAx] le one rate) (ha : Γ ⊢[PRAAx] rows (shiftBody a) x rate A)
    (hb : Γ ⊢[PRAAx] rows (shiftBody b) x rate B) :
    Γ ⊢[PRAAx] rows (gapBody a b) (gapData b X x) rate (A*(two*cap B rate)) := by
  refine .allI (.allI (.impI ?_))
  let sh (z : PTm n) := Syn.shift (Syn.shift z)
  let r : PTm (n+2) := var (Fin.succ (0 : Fin (n+1)))
  let i : PTm (n+2) := var 0
  let Δ := le (cutoff (sh rate) r) (succ i) :: (Γ.map Fm.shift).map Fm.shift
  have av : Δ ⊢[PRAAx] rows (shiftBody a) (sh x) (sh rate) (sh A) := by
    simpa only [sh,Fm.shift,Syn.shift,subst_rows] using ha.shift.shift.wk
  have bv : Δ ⊢[PRAAx] rows (shiftBody b) (sh x) (sh rate) (sh B) := by
    simpa only [sh,Fm.shift,Syn.shift,subst_rows] using hb.shift.shift.wk
  have point := gap_point a b (sh X) (sh x) (sh rate) (sh A) (sh B) r i
    (Order.shift_one_le (Order.shift_one_le hr)).wk av bv Prf.hyp0
  simpa only [r,i,Δ,sh,Syn.shift,subst_cutoff,subst_gapData,subst_cap,subst_unit,PTm.subst_mul,
    two,one,PTm.subst_succ,PTm.subst_zero,Syn.subst_var] using point

private theorem low_point (a b : PTm 2) (X x rate A B t i : PTm n)
    (hr : Γ ⊢[PRAAx] le one rate) (ha : Γ ⊢[PRAAx] rows (shiftBody a) x rate A)
    (hb : Γ ⊢[PRAAx] rows (shiftBody b) x rate B)
    (hX : Γ ⊢[PRAAx] le (cutoff rate t) X)
    (hi : Γ ⊢[PRAAx] le (succ i*cutoff rate t) X) :
    Γ ⊢[PRAAx] bounded (inst2 (gapBody a b) i (gapData b X x)) (A*(num 4*(B*unit rate))) (unit t) := by
  have left := entry_bound (shiftBody a) x rate A i ha
  rw [inst2_shiftBody] at left
  have right := after_cutoff (shiftBody b) x rate B X (quo X (succ i)) t hr hb hX
    (Division.le_quo_of_mul_le (Common.succ_pos i) hi)
  exact bound_congr (gap_row a b X x i).eqSymm (.eqRefl _) (one_mul _)
    (distance_mul_left (le_refl one) (unit_positive t) left right)

private theorem low_prefix (a b : PTm 2) (X x rate A B Y t : PTm n)
    (hr : Γ ⊢[PRAAx] le one rate) (ha : Γ ⊢[PRAAx] rows (shiftBody a) x rate A)
    (hb : Γ ⊢[PRAAx] rows (shiftBody b) x rate B)
    (hY : Γ ⊢[PRAAx] le one Y) (hX : Γ ⊢[PRAAx] le (Y*cutoff rate t) X) :
    Γ ⊢[PRAAx] bounded (sum (gapBody a b) Y (gapData b X x)) (Y*(A*(num 4*(B*unit rate)))) (unit t) := by
  apply sum_bound _ _ _ _ _ (unit_positive _)
  refine .allI (.impI ?_)
  let sh (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh Y) :: Γ.map Fm.shift
  have av : Δ ⊢[PRAAx] rows (shiftBody a) (sh x) (sh rate) (sh A) := by
    simpa only [sh,Fm.shift,Syn.shift,subst_rows] using ha.shift.wk
  have bv : Δ ⊢[PRAAx] rows (shiftBody b) (sh x) (sh rate) (sh B) := by
    simpa only [sh,Fm.shift,Syn.shift,subst_rows] using hb.shift.wk
  let Z := cutoff (sh rate) (sh t)
  have coin : Δ ⊢[PRAAx] le (sh Y*Z) (sh X) := by
    simpa only [sh,Z,Syn.shift,PTm.subst_mul,subst_cutoff] using (Order.shift_le hX).wk
  have hZ := le_trans (le_congr (one_mul Z) (.eqRefl _) (mul_le_mul_right Z (Order.shift_one_le hY).wk)) coin
  have point := low_point a b (sh X) (sh x) (sh rate) (sh A) (sh B) (sh t) i
    (Order.shift_one_le hr).wk av bv hZ (le_trans (mul_le_mul_right Z (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh Y))) coin)
  simpa only [i,sh,Syn.shift,subst_gapData,PTm.subst_mul,PTm.subst_num,subst_unit] using point

/-- A split radius large enough to pay for all rows in the high part. -/
def highScale (rate A B : PTm n) := binaryLength (num 32*(two*(A*(two*cap B rate)*unit rate)))

def split (rate A B : PTm n) := cutoff rate (highScale rate A B)

/-- A complementary radius large enough to pay for all rows in the low part. -/
def lowScale (rate A B : PTm n) := binaryLength (num 32*(split rate A B*(A*(num 4*(B*unit rate)))))

def threshold (rate A B : PTm n) := split rate A B*cutoff rate (lowScale rate A B)

/-- At every later rectangular cutoff, the missing product pairs cost at most 1/16. -/
theorem rectangular_at_hyperbola (a b : PTm 2) (X x rate A B : PTm n)
    (hr : Γ ⊢[PRAAx] le one rate) (ha : Γ ⊢[PRAAx] rows (shiftBody a) x rate A)
    (hb : Γ ⊢[PRAAx] rows (shiftBody b) x rate B) (hX : Γ ⊢[PRAAx] le (threshold rate A B) X) :
    Γ ⊢[PRAAx] distanceBounded (rectangularProduct a b X x) (hyperbolicProduct a b X x) one (num 16) := by
  let g := gapBody a b
  let z := gapData b X x
  let t := highScale rate A B
  let Y := split rate A B
  let u := lowScale rate A B
  let H := two*(A*(two*cap B rate)*unit rate)
  let L := Y*(A*(num 4*(B*unit rate)))
  have h32 : Γ ⊢[PRAAx] le one (num 32) := Common.one_le_succ (num 31)
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have hY : Γ ⊢[PRAAx] le one Y := unit_positive _
  have hYX : Γ ⊢[PRAAx] le Y X := le_trans
    (le_congr (Common.mul_one_right Y) (.eqRefl _) (mul_le_mul_left Y (unit_positive (u*rate)))) hX
  have hi : Γ ⊢[PRAAx] distanceBounded (sum g X z) (sum g Y z) H (unit t) :=
    finite_tail g z rate (A*(two*cap B rate)) X t hr (gap_rows a b X x rate A B hr ha hb) hYX
  have lo : Γ ⊢[PRAAx] bounded (sum g Y z) L (unit u) := low_prefix a b X x rate A B Y u hr ha hb hY hX
  have payH : Γ ⊢[PRAAx] le (H*num 32) (one*unit t) :=
    le_congr (mul_comm _ _) (one_mul _).eqSymm (binary_length_correct (num 32*H)).andE₁
  have payL : Γ ⊢[PRAAx] le (L*num 32) (one*unit u) :=
    le_congr (mul_comm _ _) (one_mul _).eqSymm (binary_length_correct (num 32*L)).andE₁
  have hi' := distance_radius_mono _ _ _ _ one (num 32) (unit_positive t) h32 payH hi
  have lo' := bounded_radius_mono _ _ _ one (num 32) (unit_positive u) h32 payL lo
  have loDist : Γ ⊢[PRAAx] distanceBounded (sum g Y z) qzero one (num 32) :=
    bound_congr (qsub_zero_right _ (sum_canonical g Y z)).eqSymm (.eqRefl _) (.eqRefl _) lo'
  have all := distance_triangle_same _ _ _ _ _ _ h32 hi' loDist
  have norm := bound_congr (qsub_zero_right _ (sum_canonical g X z)) (.eqRefl _) (.eqRefl _) all
  exact bound_congr (gap_as_difference a b X x) (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ one (num 16) h32 h16 (le_of_eq_add (d := zero) (by ipra_ring)) norm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianDyadicHyperbolaTail

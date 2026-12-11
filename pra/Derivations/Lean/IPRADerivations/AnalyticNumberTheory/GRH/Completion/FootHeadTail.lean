import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotDisk
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootJoinHalf

/-!
# The head of a positive quadrature against a model of the whole quadrature, on the half of the inner disk

## Notation

`w`, `a` are weight and argument programs of `(node, datum)`; `F_N^d = buffer w a d N x` is the
Taylor polynomial of the degree `d` of the quadrature over the first `N` nodes
(`PrimeRemainderLaplaceCoefficientBuffer.buffer`). `M ≤ N` is the node count of the HEAD.
`halfAgreement F C p` (`FootJoinHalf`) is `|F(u/16) − C(u/16)| ≤ 2^-p` for `|u| ≤ 1`;
`innerAgreement F C p` is the same on `|ζ| ≤ 1/8`; `innerCap F A B` is `|F(u/8)| ≤ A/B` for
`|u| ≤ 1`. `X_N^J = shiftedPrefix w a N J x` is the value of the node-first quadrature of the
order `J` at displacement one.

## Results (arbitrary programs and terms, arbitrary context)

* `shifted_positive_terms`: the node contributions `w_i·E_J(a_i)` are nonnegative reals;
* `head_prefix_cap`: `X_N^J ≤ W` gives `X_M^J ≤ W` for `M ≤ N`;
* `head_inner_cap`: **`innerCap (F_M^d) W 1`** from `X_N^(d+1) ≤ W` (the head is dominated on the
  unit disk by its value at displacement one, which is at most the value of the whole window);
* `head_tail_half`: `halfAgreement (F_(M+K)^d) (F_M^d) e` from
  `FinitePolePilotTail.tail_distance` and `2·W·2^e ≤ 2^t`;
* `tail_pay`: `2·W·2^e ≤ 2^t` from `binaryLength (2·W) + e ≤ t`;
* `half_trans`: `halfAgreement` at `p+1`, `p+1` gives `p`;
* `head_half_agreement`: **the head against the model of the whole window.** From
  `innerAgreement (F_N^d) C pr`, `M ≤ N`, nonnegative real weights and arguments on the first `N`
  nodes, the floor `32·t` for the arguments of the nodes `M ≤ i < N`, `2·t ≤ d+1`, `X_N^(d+1) ≤ W`,
  `2·W·2^(e+1) ≤ 2^t` and `e+1 ≤ pr`: `halfAgreement (F_M^d) C e`. So
  `e = min(pr, t ∸ binaryLength(2·W)) ∸ 1` is admissible;
* `head_degree_down`: **the same with the degree lowered to `Kd ≤ d` on both sides.** With in
  addition `(d ∸ Kd)·W·2^(p+3) ≤ 2^(Kd+1)` and `halfAgreement C C' (p+3)` (the model in the two
  degrees), at `e = p+2`: `halfAgreement (F_M^Kd) C' (p+1)`.

Not proved here (named hypotheses): the positivity, the argument floor, the cap `W` at
displacement one, the agreement `agree` of the whole window, the payments, and `closeQ`.

## A two-sided condition on the degree (read from the statement)

`head_degree_down` asks for `Kd ≤ d` and for the guard `(d ∸ Kd)·W·2^(p+3) ≤ 2^(Kd+1)`: the second
bounds the degree `d` of the whole window ABOVE, by about `Kd + 2^(Kd ∸ (p+2))/W`. The factor
`d ∸ Kd` comes from `AnchorGermTruncation.truncation_close_unit` (through
`FootJoinHalf.buffer_half_down`), which sums `d ∸ Kd` coefficient bounds without using their
geometric decay; the same guard is `guardW` of `FootJoinHalfStart.vertical_start_half`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootHeadTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianPositiveExponentialTermBound (positive_prefix)
open GaussianPositiveRealArithmetic
  (positive positive_congr positive_multiply positive_term positiveTerms subst_positiveTerms)
open GaussianRationalDistanceOrder (distance_triangle_same distance_radius_mono)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalHorner (evaluate qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open PrimeRemainderLaplaceCoefficientBuffer (buffer subst_buffer evaluate_at)
open PrimeRemainderPositiveLaplaceDisk (disk_prefix_cap)
open PrimeRemainderPositiveLaplaceMoments (shiftedBody shiftedPrefix shifted_entry positive_prefix_order)
open FinitePolePilotTail (nodeBody nodeData argumentFloor subst_argumentFloor tail_distance
  positive_terms_mono)
open FinitePolePilotDisk (innerAgreement subst_innerAgreement node_cap)
open FootJoinAgreement (inner_mono inner_congr unit_succ)
open FootJoinHalf (halfAgreement subst_halfAgreement half_at half_of_inner half_symm half_bridge
  innerCap subst_innerCap buffer_half_down)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The value at displacement one of a head -/

/-- The node contributions `w_i·E_J(a_i)` of a positive quadrature are nonnegative reals. -/
theorem shifted_positive_terms (w a : PTm 2) (N J x : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms w N x) (ha : Γ ⊢[PRAAx] positiveTerms a N x) :
    Γ ⊢[PRAAx] positiveTerms (shiftedBody w a) N (pairT J x) := by
  unfold positiveTerms
  ipra_enter [hi] with [hw, ha]
  exact positive_congr (shifted_entry w a (var 0) _ _).eqSymm
    (positive_multiply _ _ (positive_term w _ _ (var 0) hw hi)
      (positive_prefix _ _ (positive_term a _ _ (var 0) ha hi)))

/-- A cap of the whole window at displacement one is a cap of every head. -/
theorem head_prefix_cap (w a : PTm 2) (M N J x W : PTm n) (hMN : Γ ⊢[PRAAx] le M N)
    (hw : Γ ⊢[PRAAx] positiveTerms w N x) (ha : Γ ⊢[PRAAx] positiveTerms a N x)
    (cap : Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix w a N J x)) (fstT (radiusPoint W one))) :
    Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix w a M J x)) (fstT (radiusPoint W one)) :=
  transitive
    (positive_prefix_order (shiftedBody w a) M N (pairT J x) hMN
      (shifted_positive_terms w a N J x hw ha)) cap

private theorem eight_positive : Γ ⊢[PRAAx] le one (num 8 : PTm n) :=
  le_of_eq_add (d := num 7) (by ipra_ring)

theorem head_inner_point (w a : PTm 2) (M N d x W u : PTm n) (hMN : Γ ⊢[PRAAx] le M N)
    (hw : Γ ⊢[PRAAx] positiveTerms w N x) (ha : Γ ⊢[PRAAx] positiveTerms a N x)
    (cap : Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix w a N (succ d) x)) (fstT (radiusPoint W one)))
    (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] bounded (evaluate (buffer w a d M x) (qmul (radiusPoint one (num 8)) u)) W one :=
  let pt := qmul (radiusPoint one (num 8)) u
  let hpt : Γ ⊢[PRAAx] bounded pt one one :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ eight_positive (le_refl one)) (le_refl one)
      (le_of_eq_add (d := num 7) (by ipra_ring))
      (bounded_product _ _ one (num 8) one one eight_positive (le_refl one)
        (radius_bounded one (num 8) eight_positive) hu)
  bound_congr (evaluate_at w a d M x pt).eqSymm (.eqRefl _) (.eqRefl _)
    (disk_prefix_cap w a M (succ d) x pt W (positive_terms_mono w M N x hMN hw)
      (positive_terms_mono a M N x hMN ha) hpt (head_prefix_cap w a M N (succ d) x W hMN hw ha cap))

/-- **The head is capped on the inner disk by a cap of the whole window at displacement one.** -/
theorem head_inner_cap (w a : PTm 2) (M N d x W : PTm n) (hMN : Γ ⊢[PRAAx] le M N)
    (hw : Γ ⊢[PRAAx] positiveTerms w N x) (ha : Γ ⊢[PRAAx] positiveTerms a N x)
    (cap : Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix w a N (succ d) x))
      (fstT (radiusPoint W one))) :
    Γ ⊢[PRAAx] innerCap (buffer w a d M x) W one := by
  unfold innerCap
  ipra_enter [hu] with [hMN, hw, ha, cap] using [shiftedPrefix, subst_bounded, subst_radiusPoint,
    subst_buffer, subst_positiveTerms]
  exact head_inner_point w a _ _ _ _ _ (var 0) hMN hw ha cap hu

/-! ### The tail on the half of the inner disk -/

theorem head_tail_point (w a : PTm 2) (M K d x W t e u : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms w (M+K) x) (ha : Γ ⊢[PRAAx] positiveTerms a (M+K) x)
    (floor : Γ ⊢[PRAAx] argumentFloor a M K x (num 32*t))
    (hd : Γ ⊢[PRAAx] le (two*t) (succ d))
    (capNode : Γ ⊢[PRAAx] rationalLE
      (fstT (sum (nodeBody w a) (M+K) (nodeData (succ d) qone x))) (fstT (radiusPoint W one)))
    (pay : Γ ⊢[PRAAx] le (two*W*unit e) (unit t))
    (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (buffer w a d (M+K) x) (qmul (radiusPoint one (num 16)) u))
      (evaluate (buffer w a d M x) (qmul (radiusPoint one (num 16)) u)) one (unit e) :=
  distance_radius_mono _ _ (two*W) (unit t) one (unit e) (unit_positive t) (unit_positive e)
    (le_congr (.eqRefl _) (one_mul _).eqSymm pay)
    (tail_distance w a M K d x u W t hw ha hu floor hd capNode)

/-- **The whole window and its head on the half of the inner disk**: within `2^-e` if
`2·W·2^e ≤ 2^t`. -/
theorem head_tail_half (w a : PTm 2) (M K d x W t e : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms w (M+K) x) (ha : Γ ⊢[PRAAx] positiveTerms a (M+K) x)
    (floor : Γ ⊢[PRAAx] argumentFloor a M K x (num 32*t))
    (hd : Γ ⊢[PRAAx] le (two*t) (succ d))
    (capNode : Γ ⊢[PRAAx] rationalLE
      (fstT (sum (nodeBody w a) (M+K) (nodeData (succ d) qone x))) (fstT (radiusPoint W one)))
    (pay : Γ ⊢[PRAAx] le (two*W*unit e) (unit t)) :
    Γ ⊢[PRAAx] halfAgreement (buffer w a d (M+K) x) (buffer w a d M x) e := by
  unfold halfAgreement
  ipra_enter [hu] with [hw, ha, floor, hd, capNode, pay] using [subst_bounded, subst_radiusPoint,
    subst_unit, subst_buffer, subst_positiveTerms, subst_argumentFloor]
  exact head_tail_point w a _ _ _ _ _ _ _ (var 0) hw ha floor hd capNode pay hu

/-- The payment `2·W·2^e ≤ 2^t` from `binaryLength (2·W) + e ≤ t`. -/
theorem tail_pay (W e t : PTm n) (h : Γ ⊢[PRAAx] le (binaryLength (two*W)+e) t) :
    Γ ⊢[PRAAx] le (two*W*unit e) (unit t) :=
  le_trans (mul_le_mul_right (unit e) (binary_length_correct (two*W)).andE₁)
    (le_congr (pw_add two (binaryLength (two*W)) e) (.eqRefl _)
      (pw_le_pw_exp Common.one_le_two h))

/-! ### Two steps on the half of the inner disk -/

theorem half_trans_point (F G H p u : PTm n)
    (h1 : Γ ⊢[PRAAx] halfAgreement F G (succ p)) (h2 : Γ ⊢[PRAAx] halfAgreement G H (succ p))
    (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate F (qmul (radiusPoint one (num 16)) u))
      (evaluate H (qmul (radiusPoint one (num 16)) u)) one (unit p) :=
  let hk := unit_positive (Γ := Γ) (succ p)
  distance_radius_mono _ _ (one+one) (unit (succ p)) one (unit p) hk (unit_positive p)
    (le_congr (by ipra_ring : Γ ⊢[PRAAx] two*unit p ≐ (one+one)*unit p)
      ((one_mul _).eqTrans (unit_succ p)).eqSymm (le_refl (two*unit p)))
    (distance_triangle_same _ _ _ one one (unit (succ p)) hk (half_at F G (succ p) u h1 hu)
      (half_at G H (succ p) u h2 hu))

/-- Two agreements `2^-(p+1)` on the half of the inner disk give `2^-p`. -/
theorem half_trans (F G H p : PTm n)
    (h1 : Γ ⊢[PRAAx] halfAgreement F G (succ p)) (h2 : Γ ⊢[PRAAx] halfAgreement G H (succ p)) :
    Γ ⊢[PRAAx] halfAgreement F H p := by
  unfold halfAgreement
  ipra_enter [hu] with [h1, h2] using [subst_bounded, subst_halfAgreement, subst_radiusPoint,
    subst_unit]
  exact half_trans_point _ _ _ _ (var 0) h1 h2 hu

/-! ### The head against the model of the whole window -/

/-- The window of `N` nodes as the window of `M + (N ∸ M)` nodes. -/
theorem buffer_count_congr (w a : PTm 2) (d N N' x : PTm n) (h : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] buffer w a d N x ≐ buffer w a d N' x := by
  ipra_congr (buffer w a (var 0) (var 1) (var 2) : PTm 3) with [Prf.eqRefl d, h, Prf.eqRefl x]
    using [subst_buffer]

/-- **The head of a positive quadrature agrees on the half of the inner disk with every chart that
agrees with the whole quadrature on the inner disk**, if the nodes outside the head have arguments
at least `32·t`: the loss is `e + 1 ≤ pr` and `2·W·2^(e+1) ≤ 2^t`. -/
theorem head_half_agreement (w a : PTm 2) (M N d x C W t e pr : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N)
    (hw : Γ ⊢[PRAAx] positiveTerms w N x) (ha : Γ ⊢[PRAAx] positiveTerms a N x)
    (floor : Γ ⊢[PRAAx] argumentFloor a M (monus N M) x (num 32*t))
    (hd : Γ ⊢[PRAAx] le (two*t) (succ d))
    (cap : Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix w a N (succ d) x))
      (fstT (radiusPoint W one)))
    (pay : Γ ⊢[PRAAx] le (two*W*unit (succ e)) (unit t))
    (hprec : Γ ⊢[PRAAx] le (succ e) pr)
    (agree : Γ ⊢[PRAAx] innerAgreement (buffer w a d N x) C pr) :
    Γ ⊢[PRAAx] halfAgreement (buffer w a d M x) C e :=
  let K := monus N M
  let address : Γ ⊢[PRAAx] N ≐ M+K := eq_add_of_le hMN
  let hle : Γ ⊢[PRAAx] le (M+K) N := le_congr address (.eqRefl N) (le_refl N)
  let hw' := positive_terms_mono w (M+K) N x hle hw
  let ha' := positive_terms_mono a (M+K) N x hle ha
  let cap' : Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix w a (M+K) (succ d) x))
      (fstT (radiusPoint W one)) :=
    rationalLE_congr
      (congrFst (sum_index_congr (shiftedBody w a) address (.eqRefl (pairT (succ d) x))))
      (.eqRefl _) cap
  let agree' : Γ ⊢[PRAAx] innerAgreement (buffer w a d (M+K) x) C pr :=
    inner_congr _ _ _ _ _ _ (buffer_count_congr w a d N (M+K) x address) (.eqRefl C) (.eqRefl pr)
      agree
  half_trans _ _ _ e
    (half_symm _ _ _
      (head_tail_half w a M K d x W t (succ e) hw' ha' floor hd
        (node_cap w a (M+K) (succ d) x W hw' ha' cap') pay))
    (half_of_inner _ _ _ (inner_mono _ _ _ (succ e) hprec agree'))

/-- **The head in a lower degree `Kd ≤ d` against the model in the degree `Kd`**, on the half of
the inner disk at the precision `p + 1`: the hypothesis `realK` of
`FootJoinHalfStart.vertical_start_half_core` for the head. -/
theorem head_degree_down (w a : PTm 2) (M N d Kd x C C' W t p pr : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N)
    (hw : Γ ⊢[PRAAx] positiveTerms w N x) (ha : Γ ⊢[PRAAx] positiveTerms a N x)
    (floor : Γ ⊢[PRAAx] argumentFloor a M (monus N M) x (num 32*t))
    (hd : Γ ⊢[PRAAx] le (two*t) (succ d))
    (cap : Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix w a N (succ d) x))
      (fstT (radiusPoint W one)))
    (pay : Γ ⊢[PRAAx] le (two*W*unit (succ (succ (succ p)))) (unit t))
    (hprec : Γ ⊢[PRAAx] le (succ (succ (succ p))) pr)
    (agree : Γ ⊢[PRAAx] innerAgreement (buffer w a d N x) C pr)
    (hK : Γ ⊢[PRAAx] le Kd d)
    (guardW : Γ ⊢[PRAAx] le (monus d Kd*W*unit (succ (succ (succ p)))) (one*unit (succ Kd)))
    (closeQ : Γ ⊢[PRAAx] halfAgreement C C' (succ (succ (succ p)))) :
    Γ ⊢[PRAAx] halfAgreement (buffer w a Kd M x) C' (succ p) :=
  half_bridge _ _ _ _ (succ p)
    (buffer_half_down w a d Kd M x W one (succ (succ (succ p))) hK (le_refl one)
      (head_inner_cap w a M N d x W hMN hw ha cap) guardW)
    (head_half_agreement w a M N d x C W t (succ (succ p)) pr hMN hw ha floor hd cap pay hprec
      agree)
    closeQ

#print axioms head_inner_cap
#print axioms head_tail_half
#print axioms tail_pay
#print axioms half_trans
#print axioms head_half_agreement
#print axioms head_degree_down

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootHeadTail

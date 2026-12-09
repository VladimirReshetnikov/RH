import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideTransformCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualLaplaceIteration

/-!
# Agreement of two polynomial families, carried from one chart to the next

Chart conventions of `FinitePolePilotDisk`/`FinitePolePilotTransfer`: in the coordinate `z` of a
chart the inner disk is `|z| ≤ 1/8`, the outer cap is read on `|z| ≤ 3/4`, and the next chart is
centred at `z = 1/2` (`chartOverlap New Old e`: `|New(v/8) - Old((4+v)/8)| ≤ 2^-e` for `|v| ≤ 1`).
Here both members of the comparison are arbitrary polynomials `W` and `Q` of degree `d` (not a
window against a germ): in the application `W` is a chart of the rotated window and `Q` a chart of
the continued transform.

* `pairRows W Q d p`: the table `|c_j(W) - c_j(Q)| ≤ 8^j/2^p` for `j ≤ d`;
* `disk_of_pair_rows`, `pair_rows_of_disk`: the table at `p ≥ ℓ = binaryLength (d+1)` gives the
  agreement `2^-(p ∸ ℓ)` on the inner disk (each of the `d+1` terms is at most `2^-p` there, so
  the conversion costs `ℓ` bits, not `d+1`), and an agreement `2^-k` on the inner disk gives the
  table at `k`;
* `pair_disk_agreement`: if `|W| ≤ Aw` and `|Q| ≤ Aq` on `|z| ≤ 3/4` and `|W - Q| ≤ 2^-p` on the
  inner disk with `inputPrecision Mo (clock Mo k 8) ≤ p`, `Mo = Aw + Aq`, then
  `|W - Q| ≤ 2^-k` on the inner disk about the next centre (eight shifts of the two-radius
  estimate, `FinitePolePilotChain.shifted_disk_at`, on the difference);
* `pair_step`: the table of `(W, Q)` at `p ≥ inputPrecision Mo (clock Mo (k+2) 8) + ℓ` (`stepDemand`), the
  caps, and the overlaps `chartOverlap W' W (k+2)`, `chartOverlap Q' Q (k+2)` give the table of
  the next pair `(W', Q')` at `k`;
* `rotated_pair_point`: the table at the same precision and a unit `e` give
  `|W(e·(4+v)/8) - Q(e·(4+v)/8)| ≤ 2^-k`: the last step may leave the chart in any direction
  (the disks are invariant under rotation).

The precision lost per step is that of the two-radius chain: with `L = binaryLength Mo`,
`clock Mo k 8 + L + 4 = 2^8 (k + L + 4)`, so the step demands
`p = 2^9 (k + 2 + L + 4) - L - 5 + ℓ` for an output `k`: linear in `k` with factor `2^9`, and
only logarithmic in the degree (which matters: on the schedule of `ActualScheduleClock` the degree
of the last stage is `⌊P/5⌋ - 1`, proportional to its precision `P`).

Not proved here: nothing beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideTransformPair

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient)
open GaussianBivariatePowerExpansion (evaluate_power_sum)
open GaussianCoefficientL1 (subCoefficients subst_subCoefficients)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono bounded_radius_mono_den)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (canonical evaluate qadd qmul qzero subst_qmul subst_qadd)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalMetric (bounded distanceBounded qsub_canonical subst_bounded)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation subst_dilated)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_right bounded_difference)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open FinitePolePilotChain (diskCap subst_diskCap disk_cap_at shifted_disk_at)
open FinitePolePilotDisk (innerAgreement subst_innerAgreement inner_at initial_circle)
open FinitePolePilotTransfer (chartOverlap subst_chartOverlap overlap_at)
open ActualLaplaceIteration (monus_payment)
open PrimeRemainderCauchyPolynomialDifference (difference_length difference_coefficient difference_evaluation)
open PrimeRemainderCauchyScaledCircle (unitCircle evaluatedCircle coefficient_bound)
open PrimeRemainderLaplaceCauchyDiskCaps (defectCircle subst_defectCircle)
open PrimeRemainderTwoRadiusChain (clock subst_clock)
open PrimeRemainderTwoRadiusPropagation (inputPrecision subst_inputPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The coefficient table of two polynomials -/

/-- `|c_j(W) - c_j(Q)| ≤ 8^j/2^p` for every `j ≤ d`. -/
def pairRows (W Q d p : PTm n) : Fm PTm n := .all
  (lt (var 0) (succ (Syn.shift d)) ⟶
    distanceBounded (coefficient (Syn.shift W) (Syn.shift d) (var 0))
      (coefficient (Syn.shift Q) (Syn.shift d) (var 0)) (unit (num 3*var 0)) (unit (Syn.shift p)))
ipra_subst pairRows [Syn.shift_subst,Syn.subst_shift]

theorem pair_rows_at (W Q d p j : PTm n) (h : Γ ⊢[PRAAx] pairRows W Q d p) (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] distanceBounded (coefficient W d j) (coefficient Q d j) (unit (num 3*j)) (unit p) := by
  ipra_elim h at j with [hj] using [pairRows]

private theorem eight_positive : Γ ⊢[PRAAx] le one (num 8 : PTm n) := le_of_eq_add (d := num 7) (by ipra_ring)

private theorem four_positive : Γ ⊢[PRAAx] le one (num 4 : PTm n) := le_of_eq_add (d := num 3) (by ipra_ring)

private theorem eight_power (j : PTm n) : Γ ⊢[PRAAx] pw (num 8) j ≐ unit (num 3*j) :=
  (congrAp2 powF (.eqRefl _) ((pw_succ two two).eqTrans
    ((congrMul ((Common.pw_two two).eqTrans (by ipra_ring : Γ ⊢[PRAAx] two*two ≐ num 4)) (.eqRefl two)).eqTrans
      (by ipra_ring))).eqSymm).eqTrans (pw_pow two (num 3) j)

private theorem zero_bound (A D : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] bounded qzero A D :=
  (GaussianReconstructionRoots.distance_zero_iff qzero A D hd).iffMp
    (GaussianRationalDistanceOrder.distance_radius_mono_same hd (zero_le A)
      (GaussianRationalPowerDifference.distance_refl_zero qzero D hd))

/-- Every one of the first `N` rows is at most `1/2^p`. -/
def flatRows (f : PTm 2) (N x p : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ bounded (inst2 f (var 0) (Syn.shift x)) one (unit (Syn.shift p)))
ipra_subst flatRows [Syn.shift_subst,Syn.subst_shift]

private theorem flat_at (f : PTm 2) (N x p i : PTm n) (h : Γ ⊢[PRAAx] flatRows f N x p)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] bounded (inst2 f i x) one (unit p) := by
  ipra_elim h at i with [hi] using [flatRows]

/-- `N` rows of norm at most `1/2^p` sum to at most `N/2^p`. -/
theorem flat_sum (f : PTm 2) (N x p : PTm n) (h : Γ ⊢[PRAAx] flatRows f N x p) :
    Γ ⊢[PRAAx] bounded (sum f N x) N (unit p) := by
  let I : Fm PTm (n+1) := bounded (sum f (var 0) (Syn.shift x)) (var 0) (unit (Syn.shift p))
  ipra_qfind_upto N with I (le_QF _ _) [I,subst_bounded,subst_sum,subst_unit]
  · exact bound_congr (GaussianRationalFiniteSum.sum_zero f x).eqSymm (.eqRefl _) (.eqRefl _)
      (zero_bound zero (unit p) (unit_positive p))
  · let i : PTm (n+1) := var 0
    let X := Syn.shift x
    let P := Syn.shift p
    let Δ := lt i (Syn.shift N) :: I :: Γ.map Fm.shift
    have rows : Δ ⊢[PRAAx] flatRows f (Syn.shift N) X P := by
      simpa only [Δ,X,P,Fm.shift,Syn.shift,subst_flatRows] using h.shift.wk2
    have old : Δ ⊢[PRAAx] bounded (sum f i X) i (unit P) := Prf.hyp1
    have cur := flat_at f (Syn.shift N) X P i rows Prf.hyp0
    exact bound_congr (GaussianRationalFiniteSum.sum_succ f i X).eqSymm (by ipra_ring) (.eqRefl _)
      (bounded_sum_same _ _ _ _ _ (unit_positive P) old cur)

private theorem pair_term (W Q d p z j : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z one (num 8))
    (o : Γ ⊢[PRAAx] distanceBounded (coefficient W d j) (coefficient Q d j) (unit (num 3*j)) (unit p)) :
    Γ ⊢[PRAAx] bounded (inst2 termBody j (GaussianRationalPowerExpansion.data (subCoefficients W Q (succ d)) d z))
      one (unit p) := by
  let E := subCoefficients W Q (succ d)
  have read : Γ ⊢[PRAAx] GaussianRationalMetric.qsub (coefficient W d j) (coefficient Q d j) ≐ coefficient E d j :=
    (difference_coefficient W Q d j).eqSymm
  have hden := GaussianPolynomialPerturbation.power_positive (Γ := Γ) (num 8) j eight_positive
  have e1 : Γ ⊢[PRAAx] pw (one : PTm n) j ≐ one := LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base j
  have lhs : Γ ⊢[PRAAx] unit (num 3*j)*pw one j*unit p ≐ unit (num 3*j)*unit p :=
    (congrMul (congrMul (.eqRefl _) e1) (.eqRefl _)).eqTrans (by ipra_ring)
  have rhs : Γ ⊢[PRAAx] one*(unit p*pw (num 8) j) ≐ unit (num 3*j)*unit p :=
    (congrMul (.eqRefl one) (congrMul (.eqRefl _) (eight_power j))).eqTrans (by ipra_ring)
  exact bound_congr (term_body_at E d z j).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (GaussianRationalHorner.positive_product _ _ (unit_positive p) hden)
      (unit_positive p) (le_congr lhs.eqSymm rhs.eqSymm (le_refl _))
      (bounded_product _ _ (unit (num 3*j)) (unit p) (pw one j) (pw (num 8) j) (unit_positive p) hden
        (bound_congr read (.eqRefl _) (.eqRefl _) o)
        (GaussianRationalReciprocal.bounded_power z one (num 8) j eight_positive hz)))

private theorem pair_disk_point (W Q d p u : PTm n) (hW : Γ ⊢[PRAAx] length W ≐ succ d)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d) (hp : Γ ⊢[PRAAx] le (binaryLength (succ d)) p)
    (obs : Γ ⊢[PRAAx] pairRows W Q d p) (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate W (qmul (radiusPoint one (num 8)) u))
      (evaluate Q (qmul (radiusPoint one (num 8)) u)) one (unit (monus p (binaryLength (succ d)))) := by
  let E := subCoefficients W Q (succ d)
  let z := qmul (radiusPoint one (num 8)) u
  let ℓ := binaryLength (succ d)
  have hz : Γ ⊢[PRAAx] bounded z one (num 8) :=
    bound_congr (.eqRefl _) (Common.mul_one_right one) (.eqRefl _)
      (bounded_product_one_right eight_positive (radius_bounded one (num 8) eight_positive) hu)
  have rows : Γ ⊢[PRAAx] flatRows termBody (succ d) (GaussianRationalPowerExpansion.data E d z) p := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift (succ d)) :: Γ.map Fm.shift
    simpa [Δ,E,Syn.shift,GaussianRationalPowerExpansion.subst_data,subst_subCoefficients] using
      pair_term (Syn.shift W) (Syn.shift Q) (Syn.shift d) (Syn.shift p) (Syn.shift z) (var 0)
        (by simpa [Δ,Fm.shift,Syn.shift,one] using hz.shift.wk) (obs.allOpen.wk.impE Prf.hyp0)
  have length : Γ ⊢[PRAAx] le (succ d) (unit ℓ) := (binary_length_correct (succ d)).andE₁
  have split : Γ ⊢[PRAAx] unit ℓ*unit (monus p ℓ) ≐ one*unit p :=
    (pw_add two ℓ (monus p ℓ)).eqSymm.eqTrans
      ((congrAp2 powF (eq_add_of_le hp).eqSymm (.eqRefl two)).eqTrans (one_mul _).eqSymm)
  have pay : Γ ⊢[PRAAx] le (succ d*unit (monus p ℓ)) (one*unit p) :=
    le_congr (.eqRefl _) split (mul_le_mul_right (unit (monus p ℓ)) length)
  exact bound_congr ((evaluate_power_sum (Γ := Γ) E d z (difference_length W Q d)).eqSymm.eqTrans
      (difference_evaluation (Γ := Γ) W Q d z hW hQ))
    (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (unit_positive p) (unit_positive _) pay
      (flat_sum termBody (succ d) (GaussianRationalPowerExpansion.data E d z) p rows))

/-- The table at precision `p` gives the agreement `2^-(p ∸ ℓ)` on the inner disk,
`ℓ = binaryLength (d+1)`: the `d+1` terms of size at most `2^-p` cost `ℓ` bits. -/
theorem disk_of_pair_rows (W Q d p : PTm n) (hW : Γ ⊢[PRAAx] length W ≐ succ d)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d) (hp : Γ ⊢[PRAAx] le (binaryLength (succ d)) p)
    (obs : Γ ⊢[PRAAx] pairRows W Q d p) :
    Γ ⊢[PRAAx] innerAgreement W Q (monus p (binaryLength (succ d))) := by
  unfold innerAgreement
  ipra_enter [hu] with [hW,hQ,hp,obs] using [subst_length,subst_pairRows,subst_radiusPoint,subst_unit,
    subst_binaryLength]
  exact pair_disk_point _ _ _ _ (var 0) hW hQ hp obs hu

private theorem difference_circle (F C d t A B : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ d)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (h : Γ ⊢[PRAAx] defectCircle F C t A B) :
    Γ ⊢[PRAAx] evaluatedCircle (subCoefficients F C (succ d)) t A B := by
  ipra_enter [hin] with [df := hF, dc := hC]
  simpa only [Syn.shift,GaussianCoefficientL1.subst_subCoefficients,PTm.subst_succ] using
    bound_congr (difference_evaluation (Syn.shift F) (Syn.shift C) (Syn.shift d)
        (qmul (Syn.shift t) (var 0)) df dc).eqSymm
      (.eqRefl _) (.eqRefl _) (h.allOpen.wk.impE Prf.hyp0)

private theorem pair_cauchy_row (W Q d k j : PTm n) (hW : Γ ⊢[PRAAx] length W ≐ succ d)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d) (hj : Γ ⊢[PRAAx] lt j (succ d))
    (small : Γ ⊢[PRAAx] defectCircle W Q (radiusPoint one (num 8)) one (unit k)) :
    Γ ⊢[PRAAx] distanceBounded (coefficient W d j) (coefficient Q d j) (unit (num 3*j)) (unit k) := by
  have dRead := difference_coefficient (Γ := Γ) W Q d j
  exact bound_congr dRead ((Common.mul_one_right _).eqTrans (eight_power j))
    ((congrMul (LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base j) (.eqRefl _)).eqTrans (one_mul _))
    (coefficient_bound (subCoefficients W Q (succ d)) d j one (num 8) one (unit k) (difference_length W Q d) hj
      (GaussianRationalHorner.canonical_congr dRead (qsub_canonical (coefficient W d j) (coefficient Q d j)))
      (le_refl one) eight_positive (unit_positive k)
      (difference_circle W Q d _ _ _ hW hQ small))

/-- An agreement `2^-k` on the inner disk gives the table at precision `k`. -/
theorem pair_rows_of_disk (W Q d k : PTm n) (hW : Γ ⊢[PRAAx] length W ≐ succ d)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d) (h : Γ ⊢[PRAAx] innerAgreement W Q k) :
    Γ ⊢[PRAAx] pairRows W Q d k := by
  have small := initial_circle W Q k h
  unfold pairRows
  ipra_enter [hj] with [hW,hQ,small] using [subst_length,subst_defectCircle,subst_radiusPoint,subst_unit]
  exact pair_cauchy_row _ _ _ _ (var 0) hW hQ hj small

/-! ### The two-radius chain on the difference -/

/-- The difference `W - Q` in the chart coordinate `w = 8z`. -/
def pairChart (W Q d : PTm n) : PTm n := dilated (subCoefficients W Q (succ d)) d (radiusPoint one (num 8))
ipra_subst pairChart [subst_dilated,subst_subCoefficients,subst_radiusPoint]

theorem pair_chart_value (W Q d w : PTm n) (hW : Γ ⊢[PRAAx] length W ≐ succ d)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (pairChart W Q d) w ≐
      GaussianRationalMetric.qsub (evaluate W (qmul (radiusPoint one (num 8)) w))
        (evaluate Q (qmul (radiusPoint one (num 8)) w)) :=
  (dilation_evaluation _ d _ w (difference_length W Q d)).eqTrans (difference_evaluation W Q d _ hW hQ)

private theorem pair_outer_point (W Q d Aw Aq w : PTm n) (hW : Γ ⊢[PRAAx] length W ≐ succ d)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d)
    (capW : Γ ⊢[PRAAx] diskCap W (num 3) (num 4) Aw one) (capQ : Γ ⊢[PRAAx] diskCap Q (num 3) (num 4) Aq one)
    (hw6 : Γ ⊢[PRAAx] bounded w (num 6) one) :
    Γ ⊢[PRAAx] bounded (evaluate (pairChart W Q d) w) (Aw+Aq) one := by
  let pt := qmul (radiusPoint one (num 8)) w
  have hpt : Γ ⊢[PRAAx] bounded pt (num 3) (num 4) :=
    bounded_radius_mono _ _ _ _ _ (GaussianRationalHorner.positive_product _ _ eight_positive (le_refl one))
      four_positive (le_of_eq_add (d := zero) (by ipra_ring))
      (bounded_product _ _ one (num 8) (num 6) one eight_positive (le_refl one)
        (radius_bounded one (num 8) eight_positive) hw6)
  have cw := disk_cap_at W (num 3) (num 4) Aw one pt capW hpt
  have cq := disk_cap_at Q (num 3) (num 4) Aq one pt capQ hpt
  have diff := bounded_difference _ _ Aw one Aq one (le_refl one) (le_refl one) cw cq
  exact bound_congr (pair_chart_value W Q d w hW hQ).eqSymm (by ipra_ring) (one_mul one) diff

private theorem pair_inner_point (W Q p q w : PTm n) (initial : Γ ⊢[PRAAx] innerAgreement W Q p)
    (hq : Γ ⊢[PRAAx] le q p) (hw2 : Γ ⊢[PRAAx] bounded w one two) :
    Γ ⊢[PRAAx] distanceBounded (evaluate W (qmul (radiusPoint one (num 8)) w))
      (evaluate Q (qmul (radiusPoint one (num 8)) w)) one (unit q) := by
  have hw1 : Γ ⊢[PRAAx] bounded w one one :=
    bounded_radius_mono _ _ _ _ _ Common.one_le_two (le_refl one) (le_of_eq_add (d := one) (by ipra_ring)) hw2
  exact bounded_radius_mono_den (unit_positive q) (pw_le_pw_exp Common.one_le_two hq) (inner_at W Q p w initial hw1)

theorem pair_outer (W Q d Aw Aq : PTm n) (hW : Γ ⊢[PRAAx] length W ≐ succ d)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d)
    (capW : Γ ⊢[PRAAx] diskCap W (num 3) (num 4) Aw one) (capQ : Γ ⊢[PRAAx] diskCap Q (num 3) (num 4) Aq one) :
    Γ ⊢[PRAAx] diskCap (pairChart W Q d) (num 6) one (Aw+Aq) one := by
  unfold diskCap
  ipra_enter [hw6] with [hW,hQ,capW,capQ] using [subst_length,subst_diskCap,subst_pairChart]
  exact pair_outer_point _ _ _ _ _ (var 0) hW hQ capW capQ hw6

theorem pair_inner (W Q d p q : PTm n) (hW : Γ ⊢[PRAAx] length W ≐ succ d)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d) (initial : Γ ⊢[PRAAx] innerAgreement W Q p)
    (hq : Γ ⊢[PRAAx] le q p) :
    Γ ⊢[PRAAx] diskCap (pairChart W Q d) one two one (unit q) := by
  unfold diskCap
  ipra_enter [hw2] with [hW,hQ,initial,hq] using [subst_length,subst_innerAgreement,subst_pairChart,subst_unit]
  exact bound_congr (pair_chart_value _ _ _ (var 0) hW hQ).eqSymm (.eqRefl _) (.eqRefl _)
    (pair_inner_point _ _ _ _ (var 0) initial hq hw2)

/-- **Agreement at the next centre.** Caps `Aw`, `Aq` on `|z| ≤ 3/4` and an agreement `2^-p` on the
inner disk with `inputPrecision Mo (clock Mo k 8) ≤ p` (`Mo = Aw + Aq`) give
`|W((4+v)/8) - Q((4+v)/8)| ≤ 2^-k` for `|v| ≤ 1`. -/
theorem pair_disk_agreement (W Q d Aw Aq p k v : PTm n) (hW : Γ ⊢[PRAAx] length W ≐ succ d)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d)
    (capW : Γ ⊢[PRAAx] diskCap W (num 3) (num 4) Aw one) (capQ : Γ ⊢[PRAAx] diskCap Q (num 3) (num 4) Aq one)
    (initial : Γ ⊢[PRAAx] innerAgreement W Q p)
    (hp : Γ ⊢[PRAAx] le (inputPrecision (Aw+Aq) (clock (Aw+Aq) k (num 8))) p)
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate W (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      (evaluate Q (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) one (unit k) :=
  bound_congr (pair_chart_value W Q d _ hW hQ) (.eqRefl _) (.eqRefl _)
    (shifted_disk_at (pairChart W Q d) d (Aw+Aq) k v (dilated_length _ _ _) (pair_outer W Q d Aw Aq hW hQ capW capQ)
      (pair_inner W Q d p _ hW hQ initial hp) hv)

/-! ### One step of the chain -/

private theorem next_pair_point (W Q d Aw Aq p W' Q' k v : PTm n)
    (hW : Γ ⊢[PRAAx] length W ≐ succ d) (hQ : Γ ⊢[PRAAx] length Q ≐ succ d)
    (capW : Γ ⊢[PRAAx] diskCap W (num 3) (num 4) Aw one) (capQ : Γ ⊢[PRAAx] diskCap Q (num 3) (num 4) Aq one)
    (initial : Γ ⊢[PRAAx] innerAgreement W Q p)
    (hp : Γ ⊢[PRAAx] le (inputPrecision (Aw+Aq) (clock (Aw+Aq) (k+two) (num 8))) p)
    (ovW : Γ ⊢[PRAAx] chartOverlap W' W (k+two)) (ovQ : Γ ⊢[PRAAx] chartOverlap Q' Q (k+two))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate W' (qmul (radiusPoint one (num 8)) v))
      (evaluate Q' (qmul (radiusPoint one (num 8)) v)) one (unit k) := by
  have hpos := unit_positive (Γ := Γ) (k+two)
  exact bounded_radius_mono _ _ _ _ _ hpos (unit_positive k)
    (le_of_eq_add (d := unit k) ((congrMul (.eqRefl one)
      ((pw_add two k two).eqTrans (congrMul (.eqRefl _) (Common.pw_two two)) :
        Γ ⊢[PRAAx] unit (k+two) ≐ unit k*(two*two))).eqTrans (by ipra_ring)))
    (distance_triangle_same _ _ _ (one+one) one (unit (k+two)) hpos
      (distance_triangle_same _ _ _ one one (unit (k+two)) hpos
        (overlap_at _ _ (k+two) v ovW hv)
        (pair_disk_agreement W Q d Aw Aq p (k+two) v hW hQ capW capQ initial hp hv))
      (distance_symmetric _ _ _ _ hpos (overlap_at Q' Q (k+two) v ovQ hv)))

/-- The demand of one step: the input precision of the eight shifts for the output `k+2`, plus
the `binaryLength (d+1)` bits of the conversion from the table to the inner disk. -/
def stepDemand (Mo d k : PTm n) : PTm n := inputPrecision Mo (clock Mo (k+two) (num 8))+binaryLength (succ d)
ipra_subst stepDemand [subst_inputPrecision,subst_clock,subst_binaryLength]

/-- **One step of the chain.** The table of `(W, Q)` at `p ≥ stepDemand (Aw+Aq) d k`, the caps on
`|z| ≤ 3/4`, and the overlaps of the next pair at `k+2` give the table of `(W', Q')` at `k`. -/
theorem pair_step (W Q d Aw Aq p W' Q' d' k : PTm n)
    (hW : Γ ⊢[PRAAx] length W ≐ succ d) (hQ : Γ ⊢[PRAAx] length Q ≐ succ d)
    (hW' : Γ ⊢[PRAAx] length W' ≐ succ d') (hQ' : Γ ⊢[PRAAx] length Q' ≐ succ d')
    (capW : Γ ⊢[PRAAx] diskCap W (num 3) (num 4) Aw one) (capQ : Γ ⊢[PRAAx] diskCap Q (num 3) (num 4) Aq one)
    (ovW : Γ ⊢[PRAAx] chartOverlap W' W (k+two)) (ovQ : Γ ⊢[PRAAx] chartOverlap Q' Q (k+two))
    (hp : Γ ⊢[PRAAx] le (stepDemand (Aw+Aq) d k) p)
    (obs : Γ ⊢[PRAAx] pairRows W Q d p) :
    Γ ⊢[PRAAx] pairRows W' Q' d' k := by
  have pay := monus_payment _ (binaryLength (succ d)) p hp
  have initial := disk_of_pair_rows W Q d p hW hQ pay.andE₁ obs
  refine pair_rows_of_disk W' Q' d' k hW' hQ' ?_
  have hq := pay.andE₂
  unfold innerAgreement
  ipra_enter [hv] with [hW,hQ,capW,capQ,initial,hq,ovW,ovQ] using [subst_length,subst_diskCap,
    subst_innerAgreement,subst_inputPrecision,subst_clock,subst_chartOverlap,subst_radiusPoint,subst_unit,
    subst_binaryLength]
  exact next_pair_point _ _ _ _ _ _ _ _ (Syn.shift k) (var 0) hW hQ capW capQ initial hq ovW ovQ hv

/-! ### Leaving the chart in an arbitrary direction -/

private theorem unit_times (e z A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) (he : Γ ⊢[PRAAx] bounded e one one)
    (hz : Γ ⊢[PRAAx] bounded z A D) : Γ ⊢[PRAAx] bounded (qmul e z) A D :=
  bound_congr (.eqRefl _) (one_mul A) (one_mul D) (bounded_product e z one one A D (le_refl one) hD he hz)

private theorem swap_scale (e a u : PTm n) : Γ ⊢[PRAAx] qmul e (qmul a u) ≐ qmul a (qmul e u) :=
  (qmul_associative e a u).eqSymm.eqTrans
    ((qmul_congr (GaussianRationalPowerAlgebra.qmul_commutative e a) (.eqRefl u)).eqTrans (qmul_associative a e u))

/-- The rotation of a cap on `|z| ≤ 3/4` by a factor of norm at most one. -/
theorem rotated_cap (W d e A : PTm n) (hW : Γ ⊢[PRAAx] length W ≐ succ d) (he : Γ ⊢[PRAAx] bounded e one one)
    (cap : Γ ⊢[PRAAx] diskCap W (num 3) (num 4) A one) :
    Γ ⊢[PRAAx] diskCap (dilated W d e) (num 3) (num 4) A one := by
  unfold diskCap
  ipra_enter [hz] with [hW,he,cap] using [subst_length,subst_diskCap,subst_dilated]
  exact bound_congr (dilation_evaluation _ _ _ (var 0) hW).eqSymm (.eqRefl _) (.eqRefl _)
    (disk_cap_at _ _ _ _ _ _ cap (unit_times _ _ _ _ four_positive he hz))

/-- The rotation of an inner-disk agreement by a factor of norm at most one. -/
theorem rotated_inner (W Q d e p : PTm n) (hW : Γ ⊢[PRAAx] length W ≐ succ d)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d) (he : Γ ⊢[PRAAx] bounded e one one)
    (h : Γ ⊢[PRAAx] innerAgreement W Q p) :
    Γ ⊢[PRAAx] innerAgreement (dilated W d e) (dilated Q d e) p := by
  unfold innerAgreement
  ipra_enter [hu] with [hW,hQ,he,h] using [subst_length,subst_innerAgreement,subst_dilated,subst_radiusPoint,
    subst_unit]
  have read := inner_at _ _ _ _ h (unit_times _ _ _ _ (le_refl one) he hu)
  exact distance_congr
    (((dilation_evaluation _ _ _ _ hW).eqTrans (GaussianRationalTranslation.evaluate_congr (.eqRefl _)
      (swap_scale _ _ _))).eqSymm)
    (((dilation_evaluation _ _ _ _ hQ).eqTrans (GaussianRationalTranslation.evaluate_congr (.eqRefl _)
      (swap_scale _ _ _))).eqSymm)
    (.eqRefl _) (.eqRefl _) read

/-- **The last step in an arbitrary direction.** The table of `(W, Q)` at
`p ≥ stepDemand (Aw+Aq) d k` (here with output `k+2`, as in `pair_step`) and the caps give, for
every `e` with `|e| ≤ 1` and `|v| ≤ 1`, `|W(e·(4+v)/8) - Q(e·(4+v)/8)| ≤ 2^-(k+2)`. -/
theorem rotated_pair_point (W Q d Aw Aq p k e v : PTm n)
    (hW : Γ ⊢[PRAAx] length W ≐ succ d) (hQ : Γ ⊢[PRAAx] length Q ≐ succ d)
    (capW : Γ ⊢[PRAAx] diskCap W (num 3) (num 4) Aw one) (capQ : Γ ⊢[PRAAx] diskCap Q (num 3) (num 4) Aq one)
    (hp : Γ ⊢[PRAAx] le (stepDemand (Aw+Aq) d k) p)
    (obs : Γ ⊢[PRAAx] pairRows W Q d p)
    (he : Γ ⊢[PRAAx] bounded e one one) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate W (qmul e (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))))
      (evaluate Q (qmul e (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))) one (unit (k+two)) := by
  have pay := monus_payment _ (binaryLength (succ d)) p hp
  have initial := disk_of_pair_rows W Q d p hW hQ pay.andE₁ obs
  have near := pair_disk_agreement (dilated W d e) (dilated Q d e) d Aw Aq (monus p (binaryLength (succ d))) (k+two) v
    (dilated_length _ _ _) (dilated_length _ _ _) (rotated_cap W d e Aw hW he capW) (rotated_cap Q d e Aq hQ he capQ)
    (rotated_inner W Q d e _ hW hQ he initial) pay.andE₂ hv
  exact distance_congr (dilation_evaluation _ _ _ _ hW) (dilation_evaluation _ _ _ _ hQ) (.eqRefl _) (.eqRefl _) near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideTransformPair

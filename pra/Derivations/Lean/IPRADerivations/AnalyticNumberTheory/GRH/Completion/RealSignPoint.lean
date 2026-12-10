import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSignTest
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalReciprocalLower
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError

/-!
# The points `a + 1/2^j` to the right of a root

`pointAt R k j = R_k + 1/2^j` is the point at which the real sign test is run for the root `R_k`
with `η = 1/2^j` (in the reference proof: a real `x > a` near `a`, `Lib/Analytic/Landau.lean`,
line 198, `hx : a < x`).

* `pole_at_point`: `1/(pointAt R k j − R_k) ≐ naturalPoint (2^j)`, without hypotheses. This is the
  hypothesis `hη` of `RealSignTest.real_sign_contradiction_at` and of
  `RealSignDominance.root_sum_real_dominant` with `E = 2^j`.
* `point_shift`: `|(R_k − r) − (pointAt R k j − r)| ≤ 1/2^j` for every `r`.
* `rootGap R N k Q`: `|R_k − R_i| ≥ 1/Q` for every `i < N`, `i ≠ k`.
* `gap_of_denominator`: `R_k − R_i ≠ 0` with denominator `rawDen (R_k − R_i) ≤ Q` gives
  `|R_k − R_i| ≥ 1/Q` (a nonzero Gaussian rational with denominator `q` has norm at least `1/q`).
* `separated_of_gap`: `rootGap R N k Q` and `(D + 1)·Q ≤ 2^j` give
  `RealSignDominance.separated R N (pointAt R k j) k D (2^j)`: every other root is at distance at
  least `D/2^j` from `R_k + 1/2^j`.

Hypotheses: `1 ≤ Q`, `rootGap` and the inequality `(D + 1)·Q ≤ 2^j` in `separated_of_gap`; the
nonzero difference and the bound of its denominator in `gap_of_denominator`. `rootGap` is not proved here for any list: it says that the
other roots are different from `R_k`, with a bound on the denominators of the differences.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSignPoint

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open ComplexLogarithmRemainder (scale oneCode normSq normSq_scale normSq_one)
open GaussianRationalHorner (canonical qzero qadd qmul positive_product)
open GaussianRationalMetric (qsub qnegative subst_qsub bounded distanceBounded comparison_of_cleared
  squared_tolerance_represents bounded_of_same_denominator)
open GaussianRationalReciprocal (reciprocal subst_reciprocal reciprocal_canonical reciprocal_identity
  normNumerator qone bound_congr bounded_negative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open RealSignTest (natural_point_lower)
open RealSignDominance (pole separated)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The point `R_k + 1/2^j`. -/
def pointAt (R k j : PTm n) : PTm n := qadd (entry R k) (reciprocal (naturalPoint (pw two j)))

ipra_subst pointAt [two, one]

private theorem inverse_unique (a u v : PTm n) (hu : Γ ⊢[PRAAx] canonical u)
    (hv : Γ ⊢[PRAAx] canonical v) (hU : Γ ⊢[PRAAx] qmul a u ≐ qone)
    (hV : Γ ⊢[PRAAx] qmul a v ≐ qone) : Γ ⊢[PRAAx] u ≐ v :=
  (qmul_one_right u hu).eqSymm.eqTrans ((qmul_congr (.eqRefl _) hV.eqSymm).eqTrans
    ((qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr ((qmul_commutative _ _).eqTrans hU) (.eqRefl _)).eqTrans
        ((qmul_commutative _ _).eqTrans (qmul_one_right v hv)))))

private theorem natural_point_bounded (E : PTm n) : Γ ⊢[PRAAx] bounded (naturalPoint E) E one :=
  bounded_of_same_denominator (le_refl one) (natural_point_represents E)
    (le_congr (((normSq_scale E oneCode).eqTrans (congrMul (.eqRefl _) normSq_one)).eqTrans
      (by ipra_ring)).eqSymm (.eqRefl _) (le_refl (E*E)))

private theorem natural_point_norm (E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] le one (normNumerator (naturalPoint E)) :=
  GaussianRationalLowerBounds.norm_positive (naturalPoint E) E one hE (le_refl one)
    (natural_point_lower E)

/-- `|1/E| ≤ 1/E` for the natural point `E ≥ 1`. -/
theorem step_bounded (E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] bounded (reciprocal (naturalPoint E)) one E :=
  GaussianRationalLowerBounds.inverse_bound (naturalPoint E) E one hE (le_refl one)
    (natural_point_lower E)

/-- `1/(1/E) ≐ E` for the natural point `E ≥ 1`. -/
theorem step_reciprocal (E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] reciprocal (reciprocal (naturalPoint E)) ≐ naturalPoint E := by
  have hN := natural_point_norm E hE
  have low := GaussianRationalReciprocalLower.inverse_lower (naturalPoint E) E one hE (le_refl one)
    hN (natural_point_bounded E)
  have hNh := GaussianRationalLowerBounds.norm_positive (reciprocal (naturalPoint E)) one E
    (le_refl one) hE low
  exact inverse_unique (reciprocal (naturalPoint E)) _ _ (reciprocal_canonical _)
    (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one))
    (reciprocal_identity (reciprocal (naturalPoint E)) hNh)
    ((qmul_commutative _ _).eqTrans (reciprocal_identity (naturalPoint E) hN))

private theorem add_sub_cancel (a q : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd a (reciprocal q)) a ≐ reciprocal q := by ipra_gauss_eq

private theorem shift_difference (a r h : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub a r) (qsub (qadd a h) r) ≐ qnegative h := by ipra_gauss_eq

/-- **The dominant term at `R_k + 1/2^j`**: `1/(pointAt R k j − R_k)` is the natural number `2^j`. -/
theorem pole_at_point (R k j : PTm n) :
    Γ ⊢[PRAAx] pole R (pointAt R k j) k ≐ naturalPoint (pw two j) := by
  have cancel : Γ ⊢[PRAAx] qsub (pointAt R k j) (entry R k) ≐
      reciprocal (naturalPoint (pw two j)) :=
    add_sub_cancel (entry R k) (naturalPoint (pw two j))
  have inner : Γ ⊢[PRAAx] reciprocal (qsub (pointAt R k j) (entry R k)) ≐
      reciprocal (reciprocal (naturalPoint (pw two j))) := by
    ipra_congr (reciprocal (var 0) : PTm 1) with [cancel]
  exact inner.eqTrans (step_reciprocal (pw two j) (pw_one_le Common.one_le_two j))

/-- `|(R_k − r) − (pointAt R k j − r)| ≤ 1/2^j`. -/
theorem point_shift (R k j r : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (qsub (entry R k) r) (qsub (pointAt R k j) r) one (pw two j) :=
  bound_congr (shift_difference (entry R k) r (reciprocal (naturalPoint (pw two j)))).eqSymm
    (.eqRefl _) (.eqRefl _)
    (bounded_negative _ _ _ (pw_one_le Common.one_le_two j)
      (step_bounded (pw two j) (pw_one_le Common.one_le_two j)))

/-! ## The gap of the other roots -/

/-- `|R_k − R_i| ≥ 1/Q` for every `i < N`, `i ≠ k`. -/
def rootGap (R N k Q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift k) ⟶
    lower (qsub (entry (Syn.shift R) (Syn.shift k)) (entry (Syn.shift R) (var 0))) one (Syn.shift Q))

/-- A nonzero difference with denominator at most `Q` has norm at least `1/Q`. -/
theorem gap_of_denominator (a r Q : PTm n) (hne : Γ ⊢[PRAAx] neg (qsub a r ≐ qzero))
    (hQ : Γ ⊢[PRAAx] le (rawDen (qsub a r)) Q) : Γ ⊢[PRAAx] lower (qsub a r) one Q := by
  have hN := GaussianRationalFiniteRoots.norm_positive_of_nonzero (qsub a r)
    (GaussianRationalMetric.qsub_canonical a r) hne
  exact lower_from_representation (qsub a r) (rawGaussian (qsub a r)) (rawDen (qsub a r)) one Q
    (raw_den_positive _) (le_trans (raw_den_positive _) hQ) (raw_represents _)
    (le_congr (by ipra_ring) (.eqRefl _) (le_mul_mono (le_mul_mono hQ hQ) hN))

/-- Weaken a lower bound: `|q| ≥ A/B` and `A'·B ≤ A·B'` give `|q| ≥ A'/B'`. -/
theorem lower_weaken (q A B A' B' : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hB' : Γ ⊢[PRAAx] le one B')
    (h : Γ ⊢[PRAAx] le (A'*B) (A*B')) (hl : Γ ⊢[PRAAx] lower q A B) : Γ ⊢[PRAAx] lower q A' B' :=
  RationalArgmin.transitive
    (comparison_of_cleared _ _ (A'*A') (A*A) (B'*B') (B*B) (positive_product _ _ hB' hB')
      (positive_product _ _ hB hB) (squared_tolerance_represents A' B' hB')
      (squared_tolerance_represents A B hB)
      (le_congr (by ipra_ring) (by ipra_ring) (le_mul_mono h h))) hl

/-- One root at distance at least `1/Q` from `R_k` is at distance at least `D/2^j` from
`R_k + 1/2^j`, if `(D + 1)·Q ≤ 2^j`. -/
theorem separated_at (R k j r D Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (gap : Γ ⊢[PRAAx] lower (qsub (entry R k) r) one Q)
    (pay : Γ ⊢[PRAAx] le ((D+one)*Q) (pw two j)) :
    Γ ⊢[PRAAx] lower (qsub (pointAt R k j) r) D (pw two j) :=
  lower_after_error (qsub (entry R k) r) (qsub (pointAt R k j) r) D one (pw two j) (le_refl one)
    (pw_one_le Common.one_le_two j)
    (lower_weaken _ one Q (D+one) (pw two j) hQ (pw_one_le Common.one_le_two j)
      (le_congr (.eqRefl _) (one_mul _).eqSymm pay) gap)
    (point_shift R k j r)

/-- **The separation at `R_k + 1/2^j` from the gap of the other roots.** -/
theorem separated_of_gap (R N k D Q j : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (gap : Γ ⊢[PRAAx] rootGap R N k Q) (pay : Γ ⊢[PRAAx] le ((D+one)*Q) (pw two j)) :
    Γ ⊢[PRAAx] separated R N (pointAt R k j) k D (pw two j) := by
  refine .allI (.impI (.impI ?_))
  have pay' : Γ.map Fm.shift ⊢[PRAAx]
      le ((Syn.shift D+one)*Syn.shift Q) (pw two (Syn.shift j)) := by
    simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_mul, PTm.subst_add, subst_ap2, two, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using pay.shift
  have h := separated_at (Syn.shift R) (Syn.shift k) (Syn.shift j)
    (entry (Syn.shift R) (var 0)) (Syn.shift D) (Syn.shift Q) (Order.shift_one_le hQ).wk.wk
    ((gap.allOpen.wk.impE Prf.hyp0).wk.impE Prf.hyp0)
    pay'.wk.wk
  simpa only [Syn.shift, subst_pointAt, subst_ap2, two, one, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] using h

#print axioms pole_at_point
#print axioms point_shift
#print axioms gap_of_denominator
#print axioms separated_of_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSignPoint

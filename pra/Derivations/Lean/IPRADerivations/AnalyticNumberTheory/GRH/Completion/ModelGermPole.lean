import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartDictionaryGerms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerHeadTable
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalWeightedApartness
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Core.CongruenceTactic

/-!
# The Taylor germ of one simple pole away from the centre

Let `r` (the pole) and `c` (the centre) be Gaussian rationals with `|c − r| ≥ δ = e/F`, `e, F ≥ 1`.
In the chart variable `w = z − c` the function `1/(z − r)` is `1/(w − a)`, `a = r − c`, and

  `1/(z − r) = −Σ_k (z − c)^k/(r − c)^(k+1)`      for `|z − c| < |r − c|`.

`poleGerm r c d` is the coefficient table (descending coefficients, variable `w`) of the partial sum
of degree `d`. It is built as the truncated geometric series of the reciprocal of the linear table
`poleFactor r c (w) = w + (c − r) = z − r` about the value `u = 1/(c − r)`
(`PrimeWindowTowerModelReciprocal.reciprocalTable`): its value is `u·Σ_{m ≤ d} (1 − (z − r)·u)^m`
and `1 − (z − r)·u = −w·u`, so the `m`-th term is `−(z − c)^m/(r − c)^(m+1)`.

Proved, as object derivations for arbitrary terms in an arbitrary context:

* `pole_germ_length`: the length is `d + 1`;
* `pole_germ_canonical`: canonical coefficients in the format of the continuation
  (`PrimeRemainderLaplaceCauchyDiskCaps.canonicalCoefficients`), with no hypothesis;
* `pole_guard`: `|w| ≤ δ/2` gives `|z − r| ≥ δ/2`;
* `pole_germ_error`: for every `w` with `|w| ≤ δ/2 = e/(2F)`,

      `|1/((c + w) − r) − poleGerm r c d (w)| ≤ (2F/e)/2^(d+1) = (2/δ)·2^-(d+1)`

  (the geometric tail: `(z − r)·T(w) = 1 − (−w·u)^(d+1)`, `|w·u| ≤ 1/2`, `|z − r| ≥ δ/2`);
* `pole_germ_cap_point`, `pole_germ_cap`: `|poleGerm r c d (w)| ≤ 3F/e = 3/δ` on `|w| ≤ δ/2`
  (`diskCap … e (2F) (3F) e`): the value `1/(z − r)` is at most `2/δ` and the error at most `1/δ`;
* `pole_germ`: the four statements together, the approximation as the formula
  `poleApproximation`.

Not proved here: the separation `|c − r| ≥ e/F` (`far`) and `1 ≤ e`, `1 ≤ F` are hypotheses. The cap
is `3/δ`, not the sharp `2/δ` of the series.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelGermPole

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRationalCoefficientScaling (scaled_entry_canonical)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono
  norm_from_distance_same)
open GaussianRationalHorner (canonical evaluate positive_product qadd qmul)
open GaussianRationalLowerBounds (lower lower_congr subst_lower inverse_bound
  reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative qnegative_canonical
  qsub_canonical subst_qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (reciprocal qone bound_congr bounded_negative bounded_power
  bounded_product power)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open PrimeWindowTowerModelGeometric (table_length)
open FinitePolePilotChain (diskCap subst_diskCap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeWindowTowerHeadTable (linearTable subst_linearTable linear_length linear_evaluation)
open PrimeWindowTowerModelReciprocal (reciprocalTable subst_reciprocalTable reciprocal_table_length
  reciprocal_table_identity)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The tables -/

/-- The linear table `w ↦ w + (c − r)`: the factor `z − r` at `z = c + w`. -/
def poleFactor (r c : PTm n) : PTm n := linearTable qone (qsub c r)

/-- The Taylor table of degree `d` of `1/(z − r)` about `c`, in the variable `w = z − c`. -/
def poleGerm (r c d : PTm n) : PTm n :=
  reciprocalTable (poleFactor r c) one d (reciprocal (qsub c r))

ipra_subst poleFactor
ipra_subst poleGerm

theorem pole_factor_length (r c : PTm n) : Γ ⊢[PRAAx] length (poleFactor r c) ≐ succ one :=
  linear_length _ _

private theorem shift_core (r c w : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul qone w) (qsub c r) ≐ qsub (qadd c w) r := by ipra_gauss_eq

/-- `poleFactor r c (w) = (c + w) − r`. -/
theorem pole_factor_evaluation (r c w : PTm n) :
    Γ ⊢[PRAAx] evaluate (poleFactor r c) w ≐ qsub (qadd c w) r :=
  (linear_evaluation qone (qsub c r) w GaussianFieldTactics.qone_recip_canonical
    (qsub_canonical _ _)).eqTrans (shift_core r c w)

theorem pole_germ_length (r c d : PTm n) : Γ ⊢[PRAAx] length (poleGerm r c d) ≐ succ d :=
  (reciprocal_table_length _ _ _ _).eqTrans (congrSucc (Common.mul_one_right d))

/-- Every stored entry of the germ is canonical. -/
theorem pole_germ_entry_canonical (r c d i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ d)) :
    Γ ⊢[PRAAx] canonical (entry (poleGerm r c d) i) :=
  scaled_entry_canonical _ _ i
    (lt_congr (.eqRefl _) ((table_length _ _ _).eqTrans (congrSucc (Common.mul_one_right d))).eqSymm hi)

/-- The germ has canonical coefficients, in the format of the continuation. -/
theorem pole_germ_canonical (r c d J : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (poleGerm r c d) d J := by
  unfold canonicalCoefficients
  ipra_enter [_hj] using [subst_poleGerm]
  exact pole_germ_entry_canonical _ _ _ _ (Common.lt_succ_of_le (Common.monus_le_self _ (var 0)))

/-! ### Reciprocals against a model, with a rational guard -/

theorem reciprocal_congr {q q' : PTm n} (h : Γ ⊢[PRAAx] q ≐ q') :
    Γ ⊢[PRAAx] reciprocal q ≐ reciprocal q' := by
  ipra_congr (reciprocal (var 0) : PTm 1) with [h]

/-- If `v·m = 1 − x` with `|v| ≥ A/G` and `|x| ≤ X/B`, then `|1/v − m| ≤ X·G/(B·A)`. -/
theorem against_model (v m x A G X B : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (hG : Γ ⊢[PRAAx] le one G) (hB : Γ ⊢[PRAAx] le one B) (hv : Γ ⊢[PRAAx] lower v A G)
    (identity : Γ ⊢[PRAAx] qmul v m ≐ qsub qone x) (hx : Γ ⊢[PRAAx] bounded x X B) :
    Γ ⊢[PRAAx] distanceBounded (reciprocal v) m (X*G) (B*A) := by
  have inverse : Γ ⊢[PRAAx] qmul v (reciprocal v) ≐ qone :=
    reciprocal_identity_of_lower v A G hA hG hv
  have product : Γ ⊢[PRAAx] qmul (qsub (reciprocal v) m) v ≐ qsub qone (qsub qone x) :=
    (qmul_commutative _ v).eqTrans
      ((multiplication_difference v (reciprocal v) m).eqSymm.eqTrans (qsub_congr inverse identity))
  have near : Γ ⊢[PRAAx] distanceBounded (qsub qone x) qone X B :=
    bound_congr (qadd_sub_cancel qone (qnegative x) (qnegative_canonical x)).eqSymm (.eqRefl _)
      (.eqRefl _) (bounded_negative x X B hB hx)
  have far : Γ ⊢[PRAAx] bounded (qsub qone (qsub qone x)) X B :=
    distance_symmetric _ _ _ _ hB near
  have cancel : Γ ⊢[PRAAx] qmul (qmul (qsub (reciprocal v) m) v) (reciprocal v) ≐
      qsub (reciprocal v) m :=
    (qmul_associative _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) inverse).eqTrans (qmul_one_right _ (qsub_canonical _ _)))
  exact bound_congr cancel (.eqRefl _) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ hB hA (bound_congr product.eqSymm (.eqRefl _) (.eqRefl _) far)
      (inverse_bound v A G hA hG hv))

/-! ### The guard and the defect on the disk `|w| ≤ δ/2` -/

private theorem guard_core (r c w : PTm n) :
    Γ ⊢[PRAAx] qnegative w ≐ qsub (qsub c r) (qsub (qadd c w) r) := by ipra_gauss_eq

/-- **The guard.** `|c − r| ≥ e/F` and `|w| ≤ e/(2F)` give `|(c + w) − r| ≥ e/(2F)`. -/
theorem pole_guard (r c e F w : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (far : Γ ⊢[PRAAx] lower (qsub c r) e F) (hw : Γ ⊢[PRAAx] bounded w e (two*F)) :
    Γ ⊢[PRAAx] lower (qsub (qadd c w) r) e (two*F) := by
  have h2F : Γ ⊢[PRAAx] le one (two*F) := positive_product two F Common.one_le_two hF
  have eA : Γ ⊢[PRAAx] e ≐ one*e := (one_mul e).eqSymm
  have eB : Γ ⊢[PRAAx] two*F ≐ succ one*F := .eqRefl _
  have near : Γ ⊢[PRAAx] distanceBounded (qsub c r) (qsub (qadd c w) r) (one*e) (succ one*F) :=
    bound_congr (guard_core r c w) eA eB (bounded_negative w e (two*F) h2F hw)
  exact lower_congr (.eqRefl _) (.eqRefl _) eB.eqSymm
    (lower_after_relative_error (qsub c r) (qsub (qadd c w) r) e F one hF (le_refl one) far near)

private theorem defect_core (r c w : PTm n)
    (hid : Γ ⊢[PRAAx] qmul (qsub c r) (reciprocal (qsub c r)) ≐ qone) :
    Γ ⊢[PRAAx] qsub qone (qmul (qsub (qadd c w) r) (reciprocal (qsub c r))) ≐
      qnegative (qmul w (reciprocal (qsub c r))) := by
  ipra_gauss_eq

private theorem half_radius (e F : PTm n) : Γ ⊢[PRAAx] le ((e*F)*two) (one*(two*F*e)) :=
  le_of_eq_add (d := zero) (by ipra_ring)

/-- **The defect.** `|1 − ((c + w) − r)/(c − r)| = |w|/|c − r| ≤ 1/2` on `|w| ≤ e/(2F)`. -/
theorem pole_small (r c e F w : PTm n) (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (far : Γ ⊢[PRAAx] lower (qsub c r) e F) (hw : Γ ⊢[PRAAx] bounded w e (two*F)) :
    Γ ⊢[PRAAx] bounded (qsub qone (qmul (evaluate (poleFactor r c) w) (reciprocal (qsub c r))))
      one two := by
  have h2F : Γ ⊢[PRAAx] le one (two*F) := positive_product two F Common.one_le_two hF
  have hid := reciprocal_identity_of_lower (qsub c r) e F he hF far
  have eq : Γ ⊢[PRAAx] qsub qone (qmul (evaluate (poleFactor r c) w) (reciprocal (qsub c r))) ≐
      qnegative (qmul w (reciprocal (qsub c r))) :=
    (qsub_congr (.eqRefl _) (qmul_congr (pole_factor_evaluation r c w) (.eqRefl _))).eqTrans
      (defect_core r c w hid)
  refine bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_negative _ one two Common.one_le_two ?_)
  exact bounded_radius_mono _ (e*F) (two*F*e) one two (positive_product _ _ h2F he)
    Common.one_le_two (half_radius e F)
    (bounded_product w _ e (two*F) F e h2F he hw (inverse_bound (qsub c r) e F he hF far))

/-! ### The error and the cap -/

/-- **The error of the pole germ.** For `|c − r| ≥ e/F` and `|w| ≤ e/(2F)`,
`|1/((c + w) − r) − poleGerm r c d (w)| ≤ 2F/(e·2^(d+1))`. -/
theorem pole_germ_error (r c d e F w : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (far : Γ ⊢[PRAAx] lower (qsub c r) e F)
    (hw : Γ ⊢[PRAAx] bounded w e (two*F)) :
    Γ ⊢[PRAAx] distanceBounded (reciprocal (qsub (qadd c w) r)) (evaluate (poleGerm r c d) w)
      (two*F) (e*unit (succ d)) := by
  have h2F : Γ ⊢[PRAAx] le one (two*F) := positive_product two F Common.one_le_two hF
  have value := pole_factor_evaluation (Γ := Γ) r c w
  have tail : Γ ⊢[PRAAx] bounded
      (power (qsub qone (qmul (evaluate (poleFactor r c) w) (reciprocal (qsub c r)))) (succ d))
      one (unit (succ d)) :=
    bound_congr (.eqRefl _) (pw_base_one (succ d)) (.eqRefl _)
      (bounded_power _ one two (succ d) Common.one_le_two (pole_small r c e F w he hF far hw))
  exact distance_congr (reciprocal_congr value) (.eqRefl _) (one_mul _) (mul_comm _ _)
    (against_model _ _ _ e (two*F) one (unit (succ d)) he h2F (unit_positive _)
      (lower_congr value.eqSymm (.eqRefl _) (.eqRefl _) (pole_guard r c e F w hF far hw))
      (reciprocal_table_identity (poleFactor r c) one d (reciprocal (qsub c r)) w
        (pole_factor_length r c)) tail)

theorem unit_succ (d : PTm n) : Γ ⊢[PRAAx] unit (succ d) ≐ two*unit d :=
  (pw_succ two d).eqTrans (mul_comm _ _)

/-- `(2F)·e ≤ F·(e·2^(d+1))`. -/
private theorem half_tail (d e F : PTm n) : Γ ⊢[PRAAx] le ((two*F)*e) (F*(e*unit (succ d))) := by
  have h : Γ ⊢[PRAAx] le ((two*F*e)*one) ((two*F*e)*unit d) :=
    mul_le_mul_left (two*F*e) (unit_positive d)
  have e1 : Γ ⊢[PRAAx] (two*F*e)*one ≐ (two*F)*e := by ipra_ring
  have e2 : Γ ⊢[PRAAx] F*(e*unit (succ d)) ≐ F*(e*(two*unit d)) :=
    congrMul (.eqRefl F) (congrMul (.eqRefl e) (unit_succ d))
  have e3 : Γ ⊢[PRAAx] F*(e*(two*unit d)) ≐ (two*F*e)*unit d := by ipra_ring
  exact le_congr e1 (e2.eqTrans e3).eqSymm h

/-- **The cap of the pole germ at a point.** `|poleGerm r c d (w)| ≤ 3F/e` for `|w| ≤ e/(2F)`. -/
theorem pole_germ_cap_point (r c d e F w : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (far : Γ ⊢[PRAAx] lower (qsub c r) e F)
    (hw : Γ ⊢[PRAAx] bounded w e (two*F)) :
    Γ ⊢[PRAAx] bounded (evaluate (poleGerm r c d) w) (num 3*F) e := by
  have h2F : Γ ⊢[PRAAx] le one (two*F) := positive_product two F Common.one_le_two hF
  have hden : Γ ⊢[PRAAx] le one (e*unit (succ d)) := positive_product _ _ he (unit_positive _)
  have close : Γ ⊢[PRAAx] distanceBounded (evaluate (poleGerm r c d) w)
      (reciprocal (qsub (qadd c w) r)) F e :=
    distance_radius_mono _ _ (two*F) (e*unit (succ d)) F e hden he (half_tail d e F)
      (distance_symmetric _ _ _ _ hden (pole_germ_error r c d e F w he hF far hw))
  have three : Γ ⊢[PRAAx] F+two*F ≐ num 3*F := by ipra_ring
  exact bound_congr (.eqRefl _) three (.eqRefl _)
    (norm_from_distance_same he close
      (inverse_bound _ e (two*F) he h2F (pole_guard r c e F w hF far hw)))

/-- **The cap of the pole germ**: `|poleGerm r c d| ≤ 3F/e` on the disk `|w| ≤ e/(2F)`. -/
theorem pole_germ_cap (r c d e F : PTm n) (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (far : Γ ⊢[PRAAx] lower (qsub c r) e F) :
    Γ ⊢[PRAAx] diskCap (poleGerm r c d) e (two*F) (num 3*F) e := by
  unfold diskCap
  ipra_enter [hw] with [he, hF, far] using [subst_poleGerm, subst_lower, subst_qsub, PTm.subst_num]
  exact pole_germ_cap_point _ _ _ _ _ (var 0) he hF far hw

/-- `|1/((c + w) − r) − G(w)| ≤ A/B` for every `w` with `|w| ≤ R/S`. -/
def poleApproximation (G r c R S A B : PTm n) : Fm PTm n := .all
  (bounded (var 0) (Syn.shift R) (Syn.shift S) ⟶
    distanceBounded (reciprocal (qsub (qadd (Syn.shift c) (var 0)) (Syn.shift r)))
      (evaluate (Syn.shift G) (var 0)) (Syn.shift A) (Syn.shift B))
ipra_subst poleApproximation [Syn.shift_subst,Syn.subst_shift]

theorem pole_approximation_at (G r c R S A B w : PTm n)
    (h : Γ ⊢[PRAAx] poleApproximation G r c R S A B) (hw : Γ ⊢[PRAAx] bounded w R S) :
    Γ ⊢[PRAAx] distanceBounded (reciprocal (qsub (qadd c w) r)) (evaluate G w) A B := by
  ipra_elim h at w with [hw] using [poleApproximation]

theorem pole_germ_approximation (r c d e F : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (far : Γ ⊢[PRAAx] lower (qsub c r) e F) :
    Γ ⊢[PRAAx] poleApproximation (poleGerm r c d) r c e (two*F) (two*F) (e*unit (succ d)) := by
  unfold poleApproximation
  ipra_enter [hw] with [he, hF, far] using [subst_poleGerm, subst_lower, subst_qsub, subst_unit]
  exact pole_germ_error _ _ _ _ _ (var 0) he hF far hw

/-- **The germ of one simple pole.** For `|c − r| ≥ e/F`, the table `poleGerm r c d` has length
`d + 1`, canonical coefficients, approximates `1/(z − r)` at `z = c + w` within
`2F/(e·2^(d+1))` on `|w| ≤ e/(2F)`, and is capped by `3F/e` there. -/
theorem pole_germ (r c d e F : PTm n) (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (far : Γ ⊢[PRAAx] lower (qsub c r) e F) :
    Γ ⊢[PRAAx] (length (poleGerm r c d) ≐ succ d) ⋏
      canonicalCoefficients (poleGerm r c d) d (succ d) ⋏
      poleApproximation (poleGerm r c d) r c e (two*F) (two*F) (e*unit (succ d)) ⋏
      diskCap (poleGerm r c d) e (two*F) (num 3*F) e :=
  .andI (pole_germ_length r c d) (.andI (pole_germ_canonical r c d (succ d))
    (.andI (pole_germ_approximation r c d e F he hF far) (pole_germ_cap r c d e F he hF far)))

#print axioms pole_germ_error
#print axioms pole_germ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelGermPole

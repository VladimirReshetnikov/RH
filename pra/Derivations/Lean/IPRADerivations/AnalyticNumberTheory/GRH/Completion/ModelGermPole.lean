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

/-- `poleFactor r c (w) = (c + w) − r`. -/
theorem pole_factor_evaluation (r c w : PTm n) :
    Γ ⊢[PRAAx] evaluate (poleFactor r c) w ≐ qsub (qadd c w) r :=
  (linear_evaluation qone (qsub c r) w GaussianFieldTactics.qone_recip_canonical
    (qsub_canonical _ _)).eqTrans (by ipra_gauss_eq)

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
  ipra_enter [_hj]
  exact pole_germ_entry_canonical _ _ _ _ (Common.lt_succ_of_le (Common.monus_le_self _ (var 0)))

/-! ### Reciprocals against a model, with a rational guard -/

theorem reciprocal_congr {q q' : PTm n} (h : Γ ⊢[PRAAx] q ≐ q') :
    Γ ⊢[PRAAx] reciprocal q ≐ reciprocal q' := by
  ipra_congr (reciprocal (var 0) : PTm 1) with [h]

/-- If `v·m = 1 − x` with `|v| ≥ A/G` and `|x| ≤ X/B`, then `|1/v − m| ≤ X·G/(B·A)`. -/
theorem against_model (v m x A G X B : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (hG : Γ ⊢[PRAAx] le one G) (hB : Γ ⊢[PRAAx] le one B) (hv : Γ ⊢[PRAAx] lower v A G)
    (identity : Γ ⊢[PRAAx] qmul v m ≐ qsub qone x) (hx : Γ ⊢[PRAAx] bounded x X B) :
    Γ ⊢[PRAAx] distanceBounded (reciprocal v) m (X*G) (B*A) :=
  bound_congr
    ((by ipra_gauss_eq :
        Γ ⊢[PRAAx] qmul x (reciprocal v) ≐ qmul (qsub qone (qmul v m)) (reciprocal v)).eqTrans
      (by clear identity; ipra_gauss_eq with [reciprocal_identity_of_lower v A G hA hG hv]))
    (.eqRefl _) (.eqRefl _)
    (bounded_product x (reciprocal v) X B G A hB hA hx (inverse_bound v A G hA hG hv))

/-! ### The guard and the defect on the disk `|w| ≤ δ/2` -/

/-- **The guard.** `|c − r| ≥ e/F` and `|w| ≤ e/(2F)` give `|(c + w) − r| ≥ e/(2F)`. -/
theorem pole_guard (r c e F w : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (far : Γ ⊢[PRAAx] lower (qsub c r) e F) (hw : Γ ⊢[PRAAx] bounded w e (two*F)) :
    Γ ⊢[PRAAx] lower (qsub (qadd c w) r) e (two*F) :=
  lower_after_relative_error (qsub c r) (qsub (qadd c w) r) e F one hF (le_refl one) far
    (bound_congr (by ipra_gauss_eq) (one_mul e).eqSymm (.eqRefl _)
      (bounded_negative w e (two*F) (positive_product two F Common.one_le_two hF) hw))

/-- **The defect.** `|1 − ((c + w) − r)/(c − r)| = |w|/|c − r| ≤ 1/2` on `|w| ≤ e/(2F)`. -/
theorem pole_small (r c e F w : PTm n) (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (far : Γ ⊢[PRAAx] lower (qsub c r) e F) (hw : Γ ⊢[PRAAx] bounded w e (two*F)) :
    Γ ⊢[PRAAx] bounded (qsub qone (qmul (evaluate (poleFactor r c) w) (reciprocal (qsub c r))))
      one two := by
  have h2F := positive_product two F Common.one_le_two hF
  have hid := reciprocal_identity_of_lower (qsub c r) e F he hF far
  have hval := pole_factor_evaluation (Γ := Γ) r c w
  exact bound_congr (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _)
    (bounded_negative _ one two Common.one_le_two
      (bounded_radius_mono _ (e*F) (two*F*e) one two (positive_product _ _ h2F he)
        Common.one_le_two (by ipra_le 0)
        (bounded_product w _ e (two*F) F e h2F he hw (inverse_bound (qsub c r) e F he hF far))))

/-! ### The error and the cap -/

/-- **The error of the pole germ.** For `|c − r| ≥ e/F` and `|w| ≤ e/(2F)`,
`|1/((c + w) − r) − poleGerm r c d (w)| ≤ 2F/(e·2^(d+1))`. -/
theorem pole_germ_error (r c d e F w : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (far : Γ ⊢[PRAAx] lower (qsub c r) e F)
    (hw : Γ ⊢[PRAAx] bounded w e (two*F)) :
    Γ ⊢[PRAAx] distanceBounded (reciprocal (qsub (qadd c w) r)) (evaluate (poleGerm r c d) w)
      (two*F) (e*unit (succ d)) :=
  let h2F := positive_product two F Common.one_le_two hF
  let value := pole_factor_evaluation (Γ := Γ) r c w
  distance_congr (reciprocal_congr value) (.eqRefl _) (one_mul _) (mul_comm _ _)
    (against_model _ _ _ e (two*F) one (unit (succ d)) he h2F (unit_positive _)
      (lower_congr value.eqSymm (.eqRefl _) (.eqRefl _) (pole_guard r c e F w hF far hw))
      (reciprocal_table_identity (poleFactor r c) one d (reciprocal (qsub c r)) w
        (pole_factor_length r c))
      (bound_congr (.eqRefl _) (pw_base_one (succ d)) (.eqRefl _)
        (bounded_power _ one two (succ d) Common.one_le_two (pole_small r c e F w he hF far hw))))

theorem unit_succ (d : PTm n) : Γ ⊢[PRAAx] unit (succ d) ≐ two*unit d :=
  (pw_succ two d).eqTrans (mul_comm _ _)

/-- `(2F)·e ≤ F·(e·2^(d+1))`. -/
private theorem half_tail (d e F : PTm n) : Γ ⊢[PRAAx] le ((two*F)*e) (F*(e*unit (succ d))) := by
  have hu := unit_positive (Γ := Γ) d
  have he := natEq (unit_succ (Γ := Γ) d)
  ipra_le 2 * 𝔞 F * 𝔞 e * sl hu with 𝔞 F * 𝔞 e * he

/-- **The cap of the pole germ at a point.** `|poleGerm r c d (w)| ≤ 3F/e` for `|w| ≤ e/(2F)`. -/
theorem pole_germ_cap_point (r c d e F w : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (far : Γ ⊢[PRAAx] lower (qsub c r) e F)
    (hw : Γ ⊢[PRAAx] bounded w e (two*F)) :
    Γ ⊢[PRAAx] bounded (evaluate (poleGerm r c d) w) (num 3*F) e :=
  let hden := positive_product _ _ he (unit_positive _)
  bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (norm_from_distance_same he
      (distance_radius_mono _ _ (two*F) (e*unit (succ d)) F e hden he (half_tail d e F)
        (distance_symmetric _ _ _ _ hden (pole_germ_error r c d e F w he hF far hw)))
      (inverse_bound _ e (two*F) he (positive_product two F Common.one_le_two hF)
        (pole_guard r c e F w hF far hw)))

/-- **The cap of the pole germ**: `|poleGerm r c d| ≤ 3F/e` on the disk `|w| ≤ e/(2F)`. -/
theorem pole_germ_cap (r c d e F : PTm n) (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (far : Γ ⊢[PRAAx] lower (qsub c r) e F) :
    Γ ⊢[PRAAx] diskCap (poleGerm r c d) e (two*F) (num 3*F) e := by
  unfold diskCap
  ipra_enter [hw] with [he, hF, far]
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
  ipra_enter [hw] with [he, hF, far]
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

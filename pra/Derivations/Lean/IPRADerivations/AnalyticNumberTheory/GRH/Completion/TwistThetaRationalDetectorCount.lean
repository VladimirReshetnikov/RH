import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMarkedFirstMoment
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.IntCertificates

/-! Charge the actual rational detector scores directly to the original
marked candidates. The positive candidate at d uses score row d-1. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRationalDetectorCount

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_represents subst_fraction)
open GaussianRationalMetric (comparison_of_cleared comparison_to_cleared)
open RationalArgmin (rationalLE transitive)
open RationalConvexSecants (scale naturalNumerator multiply_natural_representation)
open RationalSupMetric (denominatorOf numeratorOf subst_denominatorOf)
open TwistChoiceSelection (markedBody marked_body_at markedCount parameters)
open TwistThetaMarkedFirstMoment (firstMoment first_moment_lower_of_marks)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def thresholdBit (R q : PTm n) : PTm n :=
  eqb (monus (R*denominatorOf q) (two*naturalNumerator q)) zero

ipra_subst thresholdBit [naturalNumerator, numeratorOf, subst_denominatorOf, ZT.subst]

/-- The detector marks at half the positive reference scale. It
compares the encoded rational exactly by cross multiplication. -/
def detector (score : PTm 2) (R : PTm 1) : PTm 2 :=
  thresholdBit (inst1 R (var 1)) (inst2 score (pred (var 0)) (var 1))

theorem detector_at_succ (score : PTm 2) (R : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (detector score R) (succ i) x ≐
      thresholdBit (inst1 R x) (inst2 score i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![succ i, x] (detector score R) ≐ _
  simp only [detector, subst_thresholdBit, subst_inst1, subst_inst2, PTm.subst_pred,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (thresholdBit (var 0) (var 1) : PTm 2)
    with [.eqRefl (inst1 R x), congrInst2 score (pred_succ i) (.eqRefl x)] using [subst_thresholdBit]

/-- A marked positive candidate contributes at least half the reference scale. -/
theorem marked_threshold (score : PTm 2) (R : PTm 1) (i x : PTm n)
    (hR : Γ ⊢[PRAAx] le one (inst1 R x))
    (marked : Γ ⊢[PRAAx] inst2 (markedBody (detector score R)) (succ i) x ≐ one) :
    Γ ⊢[PRAAx] rationalLE (fraction (inst1 R x) two) (inst2 score i x) := by
  let s := inst1 R x
  let q := inst2 score i x
  let D := denominatorOf q
  let N := naturalNumerator q
  have read := detector_at_succ (Γ := Γ) score R i x
  have on : Γ ⊢[PRAAx] thresholdBit s q ≐ one := by
    ipra_cases (Common.eqb_zero_or_one (Γ := Γ) (monus (s*D) (two*N)) zero)
      as [off, on] with [marked, read]
    · rw [marked_body_at] at marked
      have offBit := Common.eqb_compl_zero_of_eq (read.eqTrans off)
      exact .botE _ (succ_ne_zero (marked.eqSymm.eqTrans (mul_eq_zero_of_right offBit)))
    · exact on
  have clear : Γ ⊢[PRAAx] le (s*D) (two*N) := Common.eq_of_eqb on
  have hD : Γ ⊢[PRAAx] le one D := RationalArgmin.denominator_positive q
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_of_pos
    (DiophantineNumberTheory.Coprime.pos_of_eq_mul
      (Common.pos_of_one_le (le_trans (Common.one_le_mul s D hR hD) clear)) (.eqRefl (two*N)))
  have sign : Γ ⊢[PRAAx] GaussianPositiveRealArithmetic.sign q := by
    let z := numeratorOf q
    ipra_cases (le_total (Γ := Γ) z.neg z.pos) as [ok, bad] with [hN]
    · exact ok
    · have impossible := le_congr (.eqRefl one) bad hN
      exact .botE _ (succ_ne_zero ((monus_zero one).eqSymm.eqTrans impossible))
  exact comparison_of_cleared _ _ _ _ _ _ Common.one_le_two hD
    (fraction_represents s two Common.one_le_two) (GaussianPositiveRealArithmetic.natural_representation q sign)
    (le_congr (mul_comm _ _) (mul_comm _ _) clear)

/-- An unmarked score itself is at most half the reference scale. -/
theorem unmarked_threshold (score : PTm 2) (R : PTm 1) (i x : PTm n)
    (unmarked : Γ ⊢[PRAAx] inst2 (detector score R) (succ i) x ≐ zero) :
    Γ ⊢[PRAAx] rationalLE (inst2 score i x) (fraction (inst1 R x) two) := by
  let s := inst1 R x
  let q := inst2 score i x
  let D := denominatorOf q
  let N := naturalNumerator q
  have off := (detector_at_succ score R i x).eqSymm.eqTrans unmarked
  have clear : Γ ⊢[PRAAx] le (two*N) (s*D) := by
    ipra_cases (lt_or_le (Γ := Γ) (two*N) (s*D)) as [small, large] with [off]
    · exact le_of_lt small
    · exact .botE _ (succ_ne_zero ((eqb_of_eq large).eqSymm.eqTrans off))
  let z := numeratorOf q
  have signed : Γ ⊢[PRAAx] zle z (ZT.ofNat N) := by
    change Γ ⊢[PRAAx] le (z.pos+zero) (N+z.neg)
    refine le_congr (add_zero _).eqSymm (add_comm _ _) ?_
    ipra_cases (le_total (Γ := Γ) z.neg z.pos) as [nonneg, neg]
    · exact le_congr (.eqRefl _) (eq_add_of_le nonneg) (le_refl _)
    · exact le_trans neg (le_add_right _ _)
  have scaled := PolynomialBisection.zle_scale two signed
  apply RationalArithmetic.order_of_representations _ _ z (ZT.ofNat s) D two
    (RationalRepresentations.represents_self q) (fraction_represents s two Common.one_le_two)
    (RationalArgmin.denominator_positive q) Common.one_le_two
  ipra_zle! with [scaled, clear]

/-- A rational upper bound on the exact marked score gives the
integer count inequality R * markedCount * B ≤ 2 * A. -/
theorem count_bound (score : PTm 2) (R : PTm 1) (X q a y A B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B)
    (hR : Γ ⊢[PRAAx] le one (inst1 R (parameters q a y)))
    (budget : Γ ⊢[PRAAx] rationalLE (firstMoment (detector score R) score X (parameters q a y)
      (parameters q a y)) (fraction A B)) :
    let x := parameters q a y
    Γ ⊢[PRAAx] le (inst1 R x*markedCount (detector score R) X x*B) (two*A) := by
  intro x
  let s := inst1 R x
  let M := markedCount (detector score R) X x
  let h := fraction s two
  have lower : Γ ⊢[PRAAx] rationalLE (scale M h) (firstMoment (detector score R) score X x x) := by
    apply first_moment_lower_of_marks
    ipra_enter [_hi, marked] with [hR] using [x, s, h, TwistChoiceSelection.parameters, subst_fraction, subst_inst1]
    let shifted := parameters (Syn.shift q) (Syn.shift a) (Syn.shift y)
    exact marked_threshold score R (var 0) shifted hR marked
  have raw := comparison_to_cleared _ _ _ _ _ _
    (multiply_natural_representation M h s two (fraction_represents s two Common.one_le_two))
    (fraction_represents A B hB) (transitive lower budget)
  exact le_congr (by ipra_ring) (by ipra_ring) raw

#print axioms marked_threshold
#print axioms unmarked_threshold
#print axioms count_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRationalDetectorCount

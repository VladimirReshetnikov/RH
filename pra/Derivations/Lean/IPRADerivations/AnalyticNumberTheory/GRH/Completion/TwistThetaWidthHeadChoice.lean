import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaWidthChoice

/-! Use a bound on the initial marked mass that is independent of the
table test and its margin. The final margin can therefore be set after
choosing the largest width. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWidthHeadChoice

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_represents subst_natCode add_monotone)
open RationalAlgebra (add_congr add_commutative multiply_congr positive_product)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (multiply subst_multiply)
open RationalFiniteSum (sum term sum_well_formed)
open RationalNonnegativePowers (fraction_congr)
open RationalReciprocalPowerTail (add_zero_right zero_fraction)
open RationalSumConstants (count_add)
open TwistChoiceSelection (candidateBit candidateBody chosen markedBody marked_body_at parameters)
open TwistThetaExcludedMass (annulus annulus_le reciprocalBody)
open TwistThetaExcludedMassDyadic (cutoff mass paidShells prefix_le)
open TwistThetaReciprocalChoice (reciprocalMass choose_of_reciprocal_budget)
open TwistThetaWidthAnnulus (primeCutoff)
open TwistThetaWidthChoice (acceptsOnWidths paid_shells tailCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem product_le_one {r s : PTm n} (hr : Γ ⊢[PRAAx] le r one) (hs : Γ ⊢[PRAAx] le s one) :
    Γ ⊢[PRAAx] le (r*s) one :=
  le_congr (.eqRefl _) (one_mul one) (Common.mul_le_mul hr hs)

private theorem mark_le_one (test : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] le (inst2 (markedBody test) i x) one := by
  rw [marked_body_at]
  unfold candidateBit
  exact product_le_one (product_le_one (Common.eqb_le_one _ _)
    (product_le_one (Common.eqb_le_one _ _) (product_le_one (Common.eqb_le_one _ _) (Common.eqb_le_one _ _))))
    (Common.monus_le_self _ _)

private theorem candidate_at_zero (x : PTm n) : Γ ⊢[PRAAx] candidateBit zero x ≐ zero := by
  unfold candidateBit
  ipra_cases (Common.eqb_zero_or_one (Γ := Γ) (ap1 primeCode zero) one) as [off, on]
  · exact mul_eq_zero_of_left off
  · have valid := prime_of_test (le_congr (.eqRefl one) (Common.eq_of_eqb on).eqSymm (le_refl one))
    exact .botE _ (succ_ne_zero ((monus_zero two).eqSymm.eqTrans valid.andE₁))

private theorem mark_at_zero (test : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] inst2 (markedBody test) zero x ≐ zero := by
  rw [marked_body_at]
  exact mul_eq_zero_of_left (candidate_at_zero x)

private theorem scale_zero (r : PTm n) : Γ ⊢[PRAAx] multiply (natCode zero) r ≐ natCode zero := by
  have hD := RationalArgmin.denominator_positive (Γ := Γ) r
  have rep := RationalRepresentations.represents_multiply (Γ := Γ) (natCode zero) r _ _ one _
    (natCode_represents zero) (RationalRepresentations.represents_self r)
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.multiply_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one)) rep (natCode_represents zero)
    (positive_product (le_refl one) hD) (le_refl one)
  ipra_lc

private theorem zero_row (test : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] term (reciprocalBody (markedBody test)) zero x ≐ fraction zero one := by
  simp only [term, reciprocalBody, subst_multiply, subst_natCode, subst_fraction,
    inst2, Syn.subst_var, Matrix.cons_val_zero, PTm.subst_succ, PTm.subst_zero, one]
  exact (multiply_congr (natCode_congr (mark_at_zero test x)) (.eqRefl _)).eqTrans (scale_zero _)

private theorem zero_prefix (test : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] sum (reciprocalBody (markedBody test)) one x ≐ fraction zero one := by
  let f := reciprocalBody (markedBody test)
  have read := (RationalFiniteSum.sum_succ (Γ := Γ) f zero x).eqTrans
    (add_congr ((RationalFiniteSum.sum_zero f x).eqTrans zero_fraction.eqSymm) (zero_row test x))
  exact read.eqTrans (add_zero_right _ (RationalNormalForm.normalize_well_formed _ _ (le_refl one)))

/-- The initial reciprocal head costs at most its number of slots, for
every choice of the table test. -/
theorem head_le_length (test : PTm 2) (B e x : PTm n) :
    Γ ⊢[PRAAx] rationalLE (mass (markedBody test) B e zero x) (fraction (succ B) one) := by
  let f := reciprocalBody (markedBody test)
  let tail := annulus (markedBody test) one B x
  have initial : Γ ⊢[PRAAx] cutoff B e zero ≐ B := by
    unfold cutoff
    exact (congrMul (.eqRefl B) ((congrAp2 powF (mul_zero e) (.eqRefl two)).eqTrans
      (pw_zero two))).eqTrans (Common.mul_one_right B)
  have endAt : Γ ⊢[PRAAx] TwistThetaExcludedMassDyadic.start B e zero ≐ one+B :=
    (congrSucc initial).eqTrans ((succ_eq_add_one B).eqTrans (add_comm B one))
  have massEq : Γ ⊢[PRAAx] mass (markedBody test) B e zero x ≐ tail :=
    (RationalSumSegments.sum_congr f endAt (.eqRefl x)).eqTrans
      ((RationalSumSegments.split f one B x).eqTrans
        ((add_congr (zero_prefix test x) (.eqRefl tail)).eqTrans
          ((add_commutative (fraction zero one) tail).eqTrans
            (add_zero_right tail (sum_well_formed _ _ _)))))
  have head := annulus_le (Γ := Γ) (markedBody test) (one : PTm 2) one B x zero (le_refl one) (by
    ipra_enter [_hi]
    simpa only [inst2, Syn.shift, PTm.subst_succ, PTm.subst_zero, one] using mark_le_one test (one+var 0) (Syn.shift x))
  have countRead := (sum_one_body (Γ := Γ) (one+B) zero).eqTrans
    ((add_comm one B).eqTrans (succ_eq_add_one B).eqSymm)
  exact rationalLE_congr massEq.eqSymm (fraction_congr countRead (.eqRefl one)) head

/-- The cap for excluded reciprocal mass involves only the starting
cutoff and the common geometric tail cost. -/
theorem prefix_le_length_and_tail (test : PTm 2) (B e C H x : PTm n)
    (shells : Γ ⊢[PRAAx] paidShells (markedBody test) B e C H x) :
    Γ ⊢[PRAAx] rationalLE (mass (markedBody test) B e H x) (fraction (succ B+C) one) := by
  have read := rationalLE_congr (Γ := Γ) (.eqRefl _) (count_add (succ B) C)
    (add_monotone _ _ _ _ (head_le_length test B e x) (reflexive (fraction C one)))
  exact transitive (prefix_le (markedBody test) B e C H x shells) read

/-- For the varying-width detector, reciprocal supply exceeding the
margin-independent cap yields a prime passing the fixed test. -/
theorem choose_of_length_supply (test : PTm 2) (q a k W H x s p z pᵣ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (hk : Γ ⊢[PRAAx] le two k)
    (passes : Γ ⊢[PRAAx] acceptsOnWidths test q a k W H x s p z)
    (supply :
      let B := primeCutoff q k W
      Γ ⊢[PRAAx] neg (rationalLE
        (reciprocalMass candidateBody (cutoff B (two*k) H) (parameters q a x))
        (fraction (succ B+tailCost q k) one))) :
    let D := cutoff (primeCutoff q k W) (two*k) H
    let X := parameters q a x
    let d := chosen test D X
    Γ ⊢[PRAAx] le d D ⋏ (candidateBit d X ≐ one) ⋏ (inst2 test d X ≐ zero) :=
  choose_of_reciprocal_budget test (cutoff (primeCutoff q k W) (two*k) H) (parameters q a x)
    (fraction (succ (primeCutoff q k W)+tailCost q k) one) supply
    (prefix_le_length_and_tail test (primeCutoff q k W) (two*k) (tailCost q k) H (parameters q a x)
      (paid_shells test q a k W H x s p z pᵣ hq hW hk passes))

#print axioms head_le_length
#print axioms choose_of_length_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWidthHeadChoice

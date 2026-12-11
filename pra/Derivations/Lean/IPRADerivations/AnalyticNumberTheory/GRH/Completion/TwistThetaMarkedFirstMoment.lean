import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTimedMarkedMoment
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteCauchySchwarz
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity

/-! Cauchy–Schwarz at the positive candidate indices of the original marked
prime detector and the exact time-scaled theta moment. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMarkedFirstMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BooleanBits (Bit band_bit bnot_bit left_of_band)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ZeroTest
  (selectAt_of_eq_zero selectAt_of_eq_succ)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalMetric (qnormSq)
open GaussianRationalSyntheticBounds (natCode natCode_represents natCode_nonnegative subst_natCode)
open GaussianRationalFiniteSum renaming sum → gsum
open RationalAlgebra (multiply_commutative multiply_congr positive_product)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (multiply subst_multiply)
open RationalConvexSecants (nonnegative scale)
open RationalFiniteCauchySchwarz (nonnegativeRows weightedBody weightedSquareBody weighted_cauchy_schwarz
  weighted_square_at)
open RationalFiniteSum (sum)
open TwistChoiceSelection (candidateBit candidate_guards markedBody marked_body_at markedCount parameters)
open TwistThetaCandidateReadback (primeThetaBody)
open TwistThetaMarkedMoment (markedNormBody markedNormTerm markedData marked_at)
open TwistThetaTimedMarkedMoment (timedMarkedMoment timed_marked_moment_le)
open TwistThetaTimedMoment (timedMoment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def mask (detector : PTm 2) : PTm 2 := inst2 (markedBody detector) (succ (var 0)) (fstT (var 1))
private def envelope (r : PTm 2) : PTm 2 := inst2 r (var 0) (sndT (var 1))

private theorem mask_at (detector : PTm 2) (i y z : PTm n) :
    Γ ⊢[PRAAx] inst2 (mask detector) i (pairT y z) ≐ inst2 (markedBody detector) (succ i) y := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT y z] (inst2 (markedBody detector) (succ (var 0)) (fstT (var 1))) ≐ _
  simp only [subst_inst2, PTm.subst_succ, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 _ (.eqRefl _) (fst_pair _ _)

private theorem envelope_at (r : PTm 2) (i y z : PTm n) :
    Γ ⊢[PRAAx] inst2 (envelope r) i (pairT y z) ≐ inst2 r i z := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT y z] (inst2 r (var 0) (sndT (var 1))) ≐ _
  simp only [subst_inst2, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 _ (.eqRefl _) (snd_pair _ _)

private theorem candidate_cases (d y : PTm n) : Γ ⊢[PRAAx] Bit (candidateBit d y) := by
  unfold candidateBit
  exact band_bit (Common.eqb_zero_or_one _ _) (band_bit (Common.eqb_zero_or_one _ _)
    (band_bit (Common.eqb_zero_or_one _ _) (Common.eqb_zero_or_one _ _)))

private theorem mark_cases (detector : PTm 2) (d y : PTm n) :
    Γ ⊢[PRAAx] Bit (inst2 (markedBody detector) d y) := by
  rw [marked_body_at]
  exact band_bit (candidate_cases d y) (bnot_bit (Common.eqb_zero_or_one _ _))

private theorem mark_zero (detector : PTm 2) (q a y : PTm n) :
    Γ ⊢[PRAAx] inst2 (markedBody detector) zero (parameters q a y) ≐ zero := by
  ipra_cases (mark_cases detector zero (parameters q a y)) as [z, o]
  · exact z
  · have bit := candidate_cases (Γ := (inst2 (markedBody detector) zero (parameters q a y) ≐ one) :: Γ)
      zero (parameters q a y)
    have accepted := left_of_band bit (by simpa only [marked_body_at] using o)
    exact lt_zero_absurd (i := one) _ (candidate_guards zero q a y accepted).andE₁.andE₁

private theorem mask_count (detector : PTm 2) (X q a y z : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (mask detector)) X (pairT (parameters q a y) z) ≐
      markedCount detector X (parameters q a y) := by
  let x := parameters q a y
  have h := sum_shift (Γ := Γ) (markedBody detector) X x
  have shifted : Γ ⊢[PRAAx] ap2 (sumF (mask detector)) X (pairT x z) ≐
      ap2 (sumF (shiftBody (markedBody detector))) X x := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simp only [Syn.shift, subst_pairT, inst2_shiftBody]
    exact mask_at detector _ _ _
  exact shifted.eqTrans ((zero_add _).eqSymm.eqTrans
    ((congrAdd (mark_zero detector q a y).eqSymm (.eqRefl _)).eqTrans h.eqSymm))

/-- The original inclusive count has only the positive candidate slots,
since the primality condition rules out the index zero. -/
theorem marked_count_le (detector : PTm 2) (X q a y : PTm n) :
    Γ ⊢[PRAAx] le (markedCount detector X (parameters q a y)) X := by
  let x := parameters q a y
  have bound : Γ ⊢[PRAAx] le (ap2 (sumF (mask detector)) X (pairT x zero)) (X*one) := by
    apply sum_le_uniform_bound
    ipra_enter [_hi] using [x, TwistChoiceSelection.parameters, subst_pairT]
    let shifted := parameters (Syn.shift q) (Syn.shift a) (Syn.shift y)
    refine le_congr (mask_at detector (var 0) shifted zero).eqSymm (.eqRefl _) ?_
    ipra_cases (mark_cases detector (succ (var 0)) shifted) as [unmarked, marked]
    · exact le_congr unmarked.eqSymm (.eqRefl _) (zero_le one)
    · exact le_congr marked.eqSymm (.eqRefl _) (le_refl one)
  exact le_congr (mask_count detector X q a y zero) (Common.mul_one_right X) bound

private theorem multiply_nat_zero (r : PTm n) : Γ ⊢[PRAAx] multiply (natCode zero) r ≐ natCode zero := by
  have hd := RationalArgmin.denominator_positive (Γ := Γ) r
  have rep := RationalRepresentations.represents_multiply (Γ := Γ) (natCode zero) r _ _ one _
    (natCode_represents zero) (RationalRepresentations.represents_self r)
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.multiply_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one)) rep (natCode_represents zero)
    (positive_product (le_refl one) hd) (le_refl one)
  ipra_lc

def primeNorm (f : PTm 2) (N i x : PTm n) : PTm n :=
  qnormSq (gsum (primeThetaBody f) N (pairT (succ i) x))

/-- Only actual positive candidates with a detector mark need a
squared-envelope comparison. -/
def envelopeBound (f detector r : PTm 2) (N X U V x y z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift X) ⟶
    (inst2 (markedBody detector) (succ (var 0)) (Syn.shift y) ≐ one) ⟶
      rationalLE (multiply (inst2 r (var 0) (Syn.shift z)) (inst2 r (var 0) (Syn.shift z)))
        (multiply (fraction (Syn.shift U) (Syn.shift V)) (primeNorm f (Syn.shift N) (var 0) (Syn.shift x))))

/-- The actual weighted first moment, with zero weight off the original mask. -/
def firstMoment (detector r : PTm 2) (X y z : PTm n) : PTm n :=
  sum (weightedBody (mask detector) (envelope r)) X (pairT y z)

private theorem first_moment_read (detector r : PTm 2) (i y z : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedBody (mask detector) (envelope r)) i (pairT y z) ≐
      scale (inst2 (markedBody detector) (succ i) y) (inst2 r i z) := by
  rw [RationalFiniteCauchySchwarz.weighted_at]
  exact multiply_congr (GaussianRationalSyntheticBounds.natCode_congr (mask_at detector i y z))
    (envelope_at r i y z)

/-- A rational fold of the same positive candidate slots and the same mask
is the original marked first moment. -/
theorem first_moment_congr (f detector r : PTm 2) (X y z x : PTm n)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift X) ⟶
      (inst2 f (var 0) (Syn.shift x) ≐
        scale (inst2 (markedBody detector) (succ (var 0)) (Syn.shift y))
          (inst2 r (var 0) (Syn.shift z))))) :
    Γ ⊢[PRAAx] sum f X x ≐ firstMoment detector r X y z := by
  unfold firstMoment
  ipra_qsum_congr [hi] using [subst_pairT]
  let Δ := lt (var 0) (Syn.shift X) :: Γ.map Fm.shift
  have read := first_moment_read (Γ := Δ) detector r (var 0) (Syn.shift y) (Syn.shift z)
  have actual := (Prf.impE rows.allOpen.wk hi).eqTrans read.eqSymm
  simpa only [RationalFiniteSum.term, Syn.shift, Δ] using GaussianRationalLinearProduct.rational_eq_of_code actual

/-- The marked sum of a constant is that constant multiplied by
the inclusive marked count. -/
theorem first_moment_constant (detector : PTm 2) (X q a y c : PTm n) :
    Γ ⊢[PRAAx] firstMoment detector RationalSumConstants.constantBody X (parameters q a y) c ≐
      scale (markedCount detector X (parameters q a y)) c := by
  let w := parameters q a y
  let r := RationalSumConstants.constantBody
  let f := natCode (mask detector)
  let x := pairT w c
  have rescale : Γ ⊢[PRAAx] RationalSumLinearity.scaledSum f X c x ≐
      firstMoment detector r X w c := by
    apply first_moment_congr
    ipra_enter [_hi] using [w, x, subst_pairT]
    let Δ := lt (var 0) (Syn.shift X) :: Γ.map Fm.shift
    let i : PTm (n+1) := var 0
    let v := Syn.shift w
    let d := Syn.shift c
    have maskCode := GaussianRationalSyntheticBounds.natCode_congr
      (mask_at (Γ := Δ) detector i v d)
    have unfoldCode : inst2 f i (pairT v d) = natCode (inst2 (mask detector) i (pairT v d)) := by
      simp only [f, inst2, subst_natCode]
    have read := (RationalSumLinearity.scaled_term (Γ := Δ) f i d (pairT v d)).eqTrans
      (multiply_congr (.eqRefl _) ((show Δ ⊢[PRAAx] inst2 f i (pairT v d) ≐ _ by
        rw [unfoldCode]; exact .eqRefl _).eqTrans maskCode))
    simpa only [RationalFiniteSum.term, RationalSumConstants.constantBody, r, scale, inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Syn.shift,
      i, v, d, w, Δ, TwistChoiceSelection.parameters, subst_pairT] using
      read.eqTrans (RationalAlgebra.multiply_commutative _ _)
  have code := (RationalSumConstants.sum_nat_codes (Γ := Γ) (mask detector) X x).eqTrans
    (GaussianRationalSyntheticBounds.natCode_congr (mask_count detector X q a y c))
  exact rescale.eqSymm.eqTrans ((RationalSumLinearity.sum_homogeneous f X c x).eqTrans
    ((multiply_congr (.eqRefl _) code).eqTrans (RationalAlgebra.multiply_commutative _ _)))

/-- Any lower bound valid at the marked candidates funds the same
bound times their original count. -/
theorem first_moment_lower_of_marks (detector r : PTm 2) (X q a y z c : PTm n)
    (funding : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift X) ⟶
      (inst2 (markedBody detector) (succ (var 0)) (Syn.shift (parameters q a y)) ≐ one) ⟶
      rationalLE (Syn.shift c) (inst2 r (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] rationalLE (scale (markedCount detector X (parameters q a y)) c)
      (firstMoment detector r X (parameters q a y) z) := by
  refine rationalLE_congr (first_moment_constant detector X q a y c) (.eqRefl _) ?_
  unfold firstMoment
  ipra_qsum_congr [hi] using [subst_pairT]
  let Δ := lt (var 0) (Syn.shift X) :: Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let x := parameters (Syn.shift q) (Syn.shift a) (Syn.shift y)
  let C := Syn.shift c
  let d := inst2 r i (Syn.shift z)
  let b := inst2 (markedBody detector) (succ i) x
  have left := first_moment_read (Γ := Δ) detector RationalSumConstants.constantBody i x C
  have right := first_moment_read (Γ := Δ) detector r i x (Syn.shift z)
  have lower : Δ ⊢[PRAAx] (b ≐ one) ⟶ rationalLE C d := by
    simpa only [x, b, C, d, i, Δ, Syn.shift, TwistChoiceSelection.parameters, subst_pairT] using Prf.impE funding.allOpen.wk hi
  have constantAt : inst2 RationalSumConstants.constantBody i C = C := RationalSumConstants.term_constant i C
  rw [constantAt] at left
  refine rationalLE_congr left.eqSymm right.eqSymm ?_
  change Δ ⊢[PRAAx] rationalLE (scale b C) (scale b d)
  ipra_cases (mark_cases detector (succ i) x) as [off, on] with [lower]
  · have bz := GaussianRationalSyntheticBounds.natCode_congr off
    have low := (multiply_congr bz (.eqRefl C)).eqTrans (multiply_nat_zero C)
    have high := (multiply_congr bz (.eqRefl d)).eqTrans (multiply_nat_zero d)
    exact rationalLE_congr low.eqSymm high.eqSymm (reflexive _)
  · exact RationalArithmetic.multiply_monotone (natCode b) C d
      (GaussianRationalSyntheticBounds.natCode_nonnegative b) (Prf.impE lower on)

/-- Adding two scores before applying the fixed detector mask adds their
two exact marked first moments. -/
theorem first_moment_additive (detector f g : PTm 2) (X y z : PTm n) :
    Γ ⊢[PRAAx] firstMoment detector (RationalArithmetic.add f g) X y z ≐
      RationalArithmetic.add (firstMoment detector f X y z) (firstMoment detector g X y z) := by
  let u := weightedBody (mask detector) (envelope f)
  let v := weightedBody (mask detector) (envelope g)
  let x := pairT y z
  have together : Γ ⊢[PRAAx] RationalSumAdditivity.addedSum u v X x x ≐
      firstMoment detector (RationalArithmetic.add f g) X y z := by
    apply first_moment_congr
    ipra_enter [_hi] using [x, subst_pairT]
    let Δ := lt (var 0) (Syn.shift X) :: Γ.map Fm.shift
    let i : PTm (n+1) := var 0
    let y' := Syn.shift y
    let z' := Syn.shift z
    let x' := pairT y' z'
    let b := natCode (inst2 (markedBody detector) (succ i) y')
    let F := inst2 f i z'
    let G := inst2 g i z'
    have read := RationalSumAdditivity.added_term (Γ := Δ) u v i x' x'
    have taken := RationalAlgebra.add_congr (first_moment_read (Γ := Δ) detector f i y' z')
      (first_moment_read detector g i y' z')
    have dist := RationalAlgebra.multiply_add (Γ := Δ) b F G
    simpa only [RationalFiniteSum.term, Syn.shift, Δ, i, x', y', z', scale, b, F, G,
      inst2, RationalArithmetic.subst_add] using
      read.eqTrans (taken.eqTrans dist.eqSymm)
  exact together.eqSymm.eqTrans (RationalSumAdditivity.sum_additive u v X x x)

private theorem square_row_le (f detector r : PTm 2) (N U V i x y z : PTm n)
    (domination : Γ ⊢[PRAAx] (inst2 (markedBody detector) (succ i) y ≐ one) ⟶
      rationalLE (multiply (inst2 r i z) (inst2 r i z)) (multiply (fraction U V) (primeNorm f N i x))) :
    Γ ⊢[PRAAx] rationalLE (inst2 (weightedSquareBody (mask detector) (envelope r)) i (pairT y z))
      (multiply (fraction U V) (markedNormTerm f detector N i x y)) := by
  rw [weighted_square_at]
  let b := inst2 (markedBody detector) (succ i) y
  let c := inst2 r i z
  let t := fraction U V
  let d := primeNorm f N i x
  have lhs : Γ ⊢[PRAAx]
      scale (inst2 (mask detector) i (pairT y z))
        (multiply (inst2 (envelope r) i (pairT y z)) (inst2 (envelope r) i (pairT y z))) ≐
      multiply (natCode b) (multiply c c) := by
    apply multiply_congr
    · ipra_congr (natCode (var 0) : PTm 1) with [mask_at detector i y z] using [subst_natCode, b]
    · exact multiply_congr (envelope_at r i y z) (envelope_at r i y z)
  refine rationalLE_congr lhs.eqSymm (.eqRefl _) ?_
  change Γ ⊢[PRAAx] rationalLE (multiply (natCode b) (multiply c c))
    (multiply t (Riemann.ZeroTest.selectAt b (natCode zero) d))
  ipra_cases (mark_cases detector (succ i) y) as [zB, oB] with [domination]
  · have eq : (b ≐ zero) :: Γ ⊢[PRAAx] natCode b ≐ natCode zero := by
      ipra_congr (natCode (var 0) : PTm 1) with [zB] using [subst_natCode, b]
    refine rationalLE_congr
      ((multiply_congr eq (.eqRefl _)).eqTrans (multiply_nat_zero _)).eqSymm ?_ (reflexive (natCode zero))
    exact ((multiply_congr (.eqRefl t) (selectAt_of_eq_zero _ _ zB)).eqTrans
      ((multiply_commutative t (natCode zero)).eqTrans (multiply_nat_zero t))).eqSymm
  · have eq : (b ≐ one) :: Γ ⊢[PRAAx] natCode b ≐ natCode one := by
      ipra_congr (natCode (var 0) : PTm 1) with [oB] using [subst_natCode, b]
    refine rationalLE_congr ((multiply_congr eq (.eqRefl _)).eqTrans ?_).eqSymm
      (multiply_congr (.eqRefl t) (selectAt_of_eq_succ _ _ oB)).eqSymm (Prf.impE domination oB)
    exact (multiply_commutative _ _).eqTrans
      (RationalSumConstants.multiply_one_right _ (RationalArithmetic.multiply_guard _ _))

/-- The square of the marked first moment is at most the original marked
count times the full time-scaled theta second moment. -/
theorem marked_first_moment_le (f detector r : PTm 2) (N X U V x q a y z : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (positive : Γ ⊢[PRAAx] nonnegativeRows r X z)
    (domination : Γ ⊢[PRAAx] envelopeBound f detector r N X U V x (parameters q a y) z) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (firstMoment detector r X (parameters q a y) z) (firstMoment detector r X (parameters q a y) z))
      (scale (markedCount detector X (parameters q a y)) (fstT (timedMoment f N X U V x))) := by
  let w := parameters q a y
  let t := fraction U V
  let d := ap2 (sumF (mask detector)) X (pairT w z)
  have envelopePositive : Γ ⊢[PRAAx] nonnegativeRows (envelope r) X (pairT w z) := by
    refine .allI (.impI ?_)
    simp only [nonnegative, Syn.shift, subst_pairT]
    exact rationalLE_congr (.eqRefl _) (envelope_at r _ _ _).eqSymm
      (Prf.impE positive.allOpen.wk Prf.hyp0)
  have cs := weighted_cauchy_schwarz (mask detector) (envelope r) X (pairT w z) envelopePositive
  have second : Γ ⊢[PRAAx] rationalLE
      (sum (weightedSquareBody (mask detector) (envelope r)) X (pairT w z))
      (timedMarkedMoment f detector N X U V x w) := by
    refine rationalLE_congr (.eqRefl _)
      (RationalSumLinearity.sum_homogeneous (markedNormBody f detector) X t (markedData N x w)) ?_
    unfold RationalSumLinearity.scaledSum
    ipra_qsum_congr [hi] using [subst_pairT, TwistThetaMarkedMoment.subst_markedData,
      TwistChoiceSelection.parameters, w, t, GaussianEuclideanDistanceName.subst_fraction]
    have read := (RationalSumLinearity.scaled_term (Γ := lt (var 0) (Syn.shift X) :: Γ.map Fm.shift) (markedNormBody f detector) (var 0)
      (fraction (Syn.shift U) (Syn.shift V)) (markedData (Syn.shift N) (Syn.shift x) (Syn.shift w))).eqTrans
      (multiply_congr (.eqRefl _) (marked_at f detector (Syn.shift N) (var 0) (Syn.shift x) (Syn.shift w)))
    simp only [Syn.shift, w, TwistChoiceSelection.parameters, subst_pairT] at read
    refine rationalLE_congr (.eqRefl _) read.eqSymm ?_
    simpa only [Syn.shift, w, TwistChoiceSelection.parameters, subst_pairT, RationalFiniteSum.term] using
      square_row_le f detector r (Syn.shift N) (Syn.shift U) (Syn.shift V) (var 0)
        (Syn.shift x) (Syn.shift w) (Syn.shift z) (Prf.impE domination.allOpen.wk hi)
  have raw := transitive second (timed_marked_moment_le f detector N X U V x q a y hV)
  have thick := RationalArithmetic.multiply_monotone (natCode d) _ _ (natCode_nonnegative d) raw
  refine rationalLE_congr (.eqRefl _) (multiply_congr ?_ (.eqRefl _)) (transitive cs thick)
  ipra_congr (natCode (var 0) : PTm 1) with [mask_count detector X q a y z] using [subst_natCode, d, w]

#print axioms first_moment_congr
#print axioms first_moment_constant
#print axioms first_moment_lower_of_marks
#print axioms first_moment_additive
#print axioms marked_count_le
#print axioms marked_first_moment_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMarkedFirstMoment

import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogRecurrence
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedFractionalNameInverse
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalQuotientPerturbation

/-! Isolate the last original Euler moment with the actual unweighted
Dirichlet denominator in the strict right half-plane. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogQuotient

open_ipra
open LeanProofs.IPRA (shiftBody)
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul qadd positive_product qmul_canonical)
open GaussianRationalMetric (distanceBounded qsub qsub_canonical)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr qadd_sub_cancel)
open GaussianRationalReciprocal (qone reciprocal bound_congr)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalLowerBounds (lower inverse_bound reciprocal_identity_of_lower)
open GaussianRationalLinearProduct (qadd_commutative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianReconstructionRoots (difference_chain)
open RetainedMobiusRightStripLower (denominatorLinear)
open RetainedFractionalNameInverse (denominator_positive sample_lower)
open RetainedVaryingEulerCutoff (data)
open RetainedVaryingEulerCutoffClock (cutoffClock)
open RetainedVaryingEulerLogCutoff (cutoffData orderData eulerOrderBody)
open RetainedVaryingEulerLogRecurrence (namedCutoff namedClock nameData namedOrderBody factorError
  triangular_recurrence_at_refined_clock_at_gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem difference_after_subtracting (x y z : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub x z) (qsub y z) ≐ qsub x y :=
  (qsub_congr (difference_chain x y z).eqSymm (.eqRefl _)).eqTrans
    ((qsub_congr (qadd_commutative _ _) (.eqRefl _)).eqTrans
      (qadd_sub_cancel _ _ (qsub_canonical x y)))

/-- Dividing out the same nonzero named value incurs only its
reciprocal-norm factor in the error. -/
private theorem isolate (H V S U A W D : PTm n)
    (hH : Γ ⊢[PRAAx] GaussianRationalHorner.canonical H)
    (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D)
    (hV : Γ ⊢[PRAAx] lower V one D)
    (h : Γ ⊢[PRAAx] distanceBounded (qadd S (qmul H V)) U A W) :
    Γ ⊢[PRAAx] distanceBounded H (quotient (qsub U S) V) (D*A) W := by
  let M := qmul H V
  have original : Γ ⊢[PRAAx] qsub (qadd S M) S ≐ M :=
    qadd_sub_cancel S M (qmul_canonical H V)
  have translated : Γ ⊢[PRAAx] qsub M (qsub U S) ≐ qsub (qadd S M) U :=
    (qsub_congr original.eqSymm (.eqRefl _)).eqTrans (difference_after_subtracting (qadd S M) U S)
  have point : Γ ⊢[PRAAx] distanceBounded M (qsub U S) A W :=
    bound_congr translated.eqSymm (.eqRefl _) (.eqRefl _) h
  have recip := inverse_bound V one D (le_refl one) hD hV
  have cancel := reciprocal_identity_of_lower V one D (le_refl one) hD hV
  have left : Γ ⊢[PRAAx] qmul (reciprocal V) M ≐ H :=
    (qmul_commutative _ _).eqTrans ((qmul_associative H V (reciprocal V)).eqTrans
      ((qmul_congr (.eqRefl H) cancel).eqTrans (qmul_one_right H hH)))
  exact distance_congr left (qmul_commutative _ _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hW recip point)

/-- At each numerical order the original finite Euler head is close to
the quotient of the next Dirichlet moment minus the lower-order terms
by the actual unweighted Dirichlet name. The error is explicit and
the denominator bound is independent of the cutoff and ordinate. -/
theorem euler_moment_against_refined_quotient_at_gap (s q o a b gapDen u v den floor X k p : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hg : Γ ⊢[PRAAx] le one gapDen) (hgb : Γ ⊢[PRAAx] le gapDen b)
    (hgap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap gapDen a b)
    (hX : Γ ⊢[PRAAx] le (namedCutoff s gapDen k) X)
    (hP : Γ ⊢[PRAAx] le (namedClock s X b k) p)
    (hPrec : Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s)) :
    let c := p+num 552
    let K := cutoffClock X (floor+p) p a b u v den
    let x := data q o c p K p a b u v den
    let z := cutoffData p k x
    let d := nameData s q o a b u v den
    let H := sum (shiftBody eulerOrderBody) X (orderData p k zero x)
    let S := sum namedOrderBody k (pairT X (pairT z d))
    let V := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den zero)
    let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den (succ k))
    Γ ⊢[PRAAx] distanceBounded H (quotient (qsub U S) V)
      ((two*denominatorLinear b)*(succ k*factorError gapDen k+two)) (unit s) := by
  intro c K x z d H S V U
  let D := two*denominatorLinear b
  have hb := hs.andE₂.andE₂.andE₁
  have ha := hs.andE₂.andE₂.andE₂.andE₁
  have gap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap b a b :=
    .andI (le_trans (le_succ_self b) ha) (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))
  have lower := sample_lower s q o a b u v den b hs hb gap hPrec
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ Common.one_le_two (denominator_positive b)
  exact isolate H V S U _ _ D (sum_canonical _ _ _) (unit_positive s) hD lower
    (triangular_recurrence_at_refined_clock_at_gap s q o a b gapDen u v den floor X k p hs hg hgb hgap hX hP)

/-- At each numerical order the original finite Euler head is close to
the quotient of the next Dirichlet moment minus the lower-order terms
by the actual unweighted Dirichlet name. The error is explicit and
the denominator bound is independent of the cutoff and ordinate. -/
theorem euler_moment_against_refined_quotient (s q o a b u v den floor X k p : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hX : Γ ⊢[PRAAx] le (namedCutoff s b k) X)
    (hP : Γ ⊢[PRAAx] le (namedClock s X b k) p)
    (hPrec : Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s)) :
    let c := p+num 552
    let K := cutoffClock X (floor+p) p a b u v den
    let x := data q o c p K p a b u v den
    let z := cutoffData p k x
    let d := nameData s q o a b u v den
    let H := sum (shiftBody eulerOrderBody) X (orderData p k zero x)
    let S := sum namedOrderBody k (pairT X (pairT z d))
    let V := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den zero)
    let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den (succ k))
    Γ ⊢[PRAAx] distanceBounded H (quotient (qsub U S) V)
      ((two*denominatorLinear b)*(succ k*factorError b k+two)) (unit s) := by
  have ha := hs.andE₂.andE₂.andE₂.andE₁
  have hgap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap b a b :=
    .andI (le_trans (le_succ_self b) ha) (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))
  exact euler_moment_against_refined_quotient_at_gap s q o a b b u v den floor X k p hs
    hs.andE₂.andE₂.andE₁ (le_refl _) hgap hX hP hPrec

/-- Use the scheduled clock to compare the finite Euler moment and the named quotient. -/
theorem euler_moment_against_quotient (s q o a b u v den floor X k : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hX : Γ ⊢[PRAAx] le (namedCutoff s b k) X)
    (hPrec : Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s)) :
    let p := namedClock s X b k
    let c := p+num 552
    let K := cutoffClock X (floor+p) p a b u v den
    let x := data q o c p K p a b u v den
    let z := cutoffData p k x
    let d := nameData s q o a b u v den
    let H := sum (shiftBody eulerOrderBody) X (orderData p k zero x)
    let S := sum namedOrderBody k (pairT X (pairT z d))
    let V := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den zero)
    let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den (succ k))
    Γ ⊢[PRAAx] distanceBounded H (quotient (qsub U S) V)
      ((two*denominatorLinear b)*(succ k*factorError b k+two)) (unit s) :=
  euler_moment_against_refined_quotient s q o a b u v den floor X k _ hs hX (le_refl _) hPrec

/-- When the right-hand moment and denominator are the same named
values, the lower-order distance is amplified only by the reciprocal
bound of the unweighted Dirichlet value. -/
theorem quotient_lower_part_distance (U V S T A W D : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D) (hV : Γ ⊢[PRAAx] lower V one D)
    (h : Γ ⊢[PRAAx] distanceBounded S T A W) :
    Γ ⊢[PRAAx] distanceBounded (quotient (qsub U S) V) (quotient (qsub U T) V) (D*A) W := by
  have delta : Γ ⊢[PRAAx] qsub (qsub U S) (qsub U T) ≐ qsub T S :=
    (qsub_congr (difference_chain U T S).eqSymm (.eqRefl _)).eqTrans
      (qadd_sub_cancel _ _ (qsub_canonical T S))
  have swapped := distance_symmetric S T A W hW h
  have near : Γ ⊢[PRAAx] distanceBounded (qsub U S) (qsub U T) A W :=
    bound_congr delta.eqSymm (.eqRefl _) (.eqRefl _) swapped
  have reciprocalBound := inverse_bound V one D (le_refl one) hD hV
  exact distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hW reciprocalBound near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogQuotient

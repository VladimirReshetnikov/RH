import IPRADerivations.Analysis.Optimization.RationalIntervalMaximum
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws

/-!
# Choosing a Gaussian rational term above a lower bound for the real mean

The index is computed by a finite maximum of the real coordinates.
Only the count needs to be positive. The terms may have either sign,
independent denominators and noncanonical codes.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRealMaximum

open_ipra

open GaussianRationalFiniteSum (sum)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (qone)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalLE rationalLE_congr transitive eq_le)
open RationalArithmetic (multiply recode recode_equal recode_guard)
open RationalGaussianRealPart (real_sum)
open RationalIntervalMaximum (point peak in_range upper attained)
open RationalSumConstants (constantBody term_constant sum_constant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def winner (f : PTm 2) (N x : PTm n) : PTm n := point (fstT f) zero N x

ipra_subst winner

theorem winner_lt (f : PTm 2) (N x : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (winner f N x) N :=
  (in_range (fstT f) x (r := zero) hN).andE₂

private theorem real_cap (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] rationalLE (fstT (sum f N x)) (multiply (natCode N) (peak (fstT f) zero N x)) := by
  let p := peak (fstT f) zero N x
  have e := (sum_constant N (recode p) (recode_guard (Γ := Γ) p)).eqTrans
    ((multiply_commutative _ (natCode N)).eqTrans (RationalDivision.multiply_recode_right _ _))
  refine rationalLE_congr (real_sum f N x).eqSymm e ?_
  refine RationalFiniteSum.sum_monotone (fstT f) constantBody N x (recode p) ?_
  unfold RationalFiniteSum.termwiseLE p
  ipra_enter [hi]
  rw [term_constant]
  exact transitive (upper (fstT f) (Syn.shift x) (zero_le _) hi) (eq_le (recode_equal _).eqSymm)

/-- The selected real part dominates every lower bound for the mean. -/
theorem winner_average (f : PTm 2) (N x a : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hS : Γ ⊢[PRAAx] rationalLE (multiply (natCode N) a) (fstT (sum f N x))) :
    Γ ⊢[PRAAx] rationalLE a (fstT (inst2 f (winner f N x) x)) := by
  have e : Γ ⊢[PRAAx] peak (fstT f) zero N x ≐ fstT (inst2 f (winner f N x) x) := by
    simpa only [winner, inst2, subst_fstT] using attained (fstT f) x (r := zero) hN
  exact rationalLE_congr (.eqRefl _) e (RationalOrderLaws.cancel_positive_rationalLE
    (RationalRepresentationOrder.positive_natCode_of_pos hN) (transitive hS (real_cap f N x)))

theorem real_one : Γ ⊢[PRAAx] fstT (qone : PTm n) ≐ natCode one :=
    (congrFst GaussianRationalNaturalScale.natural_point_one).eqSymm.eqTrans
      ((congrFst (GaussianNaturalFraction.fraction_embedding one one (le_refl one))).eqSymm.eqTrans
        ((fst_pair _ _).eqTrans (RationalNormalForm.normalize_idempotent _ _ (le_refl one))))

theorem winner_one (f : PTm 2) (N x : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hS : Γ ⊢[PRAAx] rationalLE (fstT (naturalPoint N)) (fstT (sum f N x))) :
    Γ ⊢[PRAAx] rationalLE (fstT qone) (fstT (inst2 f (winner f N x) x)) := by
  have h : Γ ⊢[PRAAx] fstT (naturalPoint N) ≐ recode (natCode N) :=
    (congrFst (GaussianNaturalFraction.fraction_embedding N one (le_refl one))).eqSymm.eqTrans
      (fst_pair _ _)
  refine rationalLE_congr real_one.eqSymm (.eqRefl _) (winner_average f N x (natCode one) hN ?_)
  exact rationalLE_congr (h.eqTrans (RationalDivision.multiply_one_right (natCode N)).eqSymm)
    (.eqRefl _) hS

#print axioms winner_lt
#print axioms winner_average
#print axioms real_one
#print axioms winner_one

end LeanProofs.IPRA.Analysis.GaussianRealMaximum

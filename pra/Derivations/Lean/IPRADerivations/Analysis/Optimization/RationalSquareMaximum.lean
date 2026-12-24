import IPRADerivations.Analysis.Optimization.RationalIntervalMaximum
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws
import IPRADerivations.Core.BindTactic

/-! # An index of greatest squared rational value

The interval search compares the squares of the original codes.
Only the last step from equality of values to equality of codes
uses well-formedness of the entries. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalSquareMaximum

open_ipra
open RationalArgmin (rationalEq rationalLE rationalLE_congr subst_rationalEq subst_rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (positive recode_eq_of_rationalEq multiply_eq_zero_right rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalIntervalMaximum (point subst_point attained)
open RationalNonzero (nonzero_or_rationalEq_zero)
open RationalNormalForm (wellFormed normalize_fixed_point normalize_well_formed)
open RationalOrderLaws (positive_square_of_nonzero sq_le_zero_implies_eq_zero)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N u : PTm n}

def argmax (f : PTm 2) (N x : PTm n) := point (multiply f f) zero N x
ipra_subst argmax [subst_point]

theorem in_range (f : PTm 2) (x : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (argmax f N x) N :=
  (RationalIntervalMaximum.in_range (r := zero) (multiply f f) x hn).andE₂

private theorem compare_at (f : PTm 2) (x : PTm n)
    (hn : Γ ⊢[PRAAx] le one N) (hu : Γ ⊢[PRAAx] lt u N) :
    Γ ⊢[PRAAx] rationalLE (multiply (inst2 f u x) (inst2 f u x))
      (multiply (inst2 f (argmax f N x) x) (inst2 f (argmax f N x) x)) := by
  have h := rationalLE_congr (.eqRefl _) (attained (r := zero) (multiply f f) x hn)
    (RationalIntervalMaximum.upper (multiply f f) x (zero_le u) hu)
  simpa only [argmax,inst2,subst_multiply] using h

theorem upper (f : PTm 2) (x : PTm n) (hu : Γ ⊢[PRAAx] lt u N) :
    Γ ⊢[PRAAx] rationalLE (multiply (inst2 f u x) (inst2 f u x))
      (multiply (inst2 f (argmax f N x) x) (inst2 f (argmax f N x) x)) :=
  compare_at f x (le_trans (Common.one_le_succ u) hu) hu

theorem dominates (f : PTm 2) (x : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalLE (multiply (inst2 f (var 0) (Syn.shift x)) (inst2 f (var 0) (Syn.shift x)))
        (Syn.shift (multiply (inst2 f (argmax f N x) x) (inst2 f (argmax f N x) x)))) := by
  ipra_bind i hi with [hn] shifting [x] using [subst_argmax,subst_inst2,subst_multiply,subst_rationalLE]
  exact compare_at f x' hn hi

theorem all_zero_of_value (f : PTm 2) (x : PTm n)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ wellFormed (inst2 f (var 0) (Syn.shift x))))
    (hz : Γ ⊢[PRAAx] rationalEq (inst2 f (argmax f N x) x) scalarZero) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 f (var 0) (Syn.shift x) ≐ scalarZero) := by
  ipra_bind i hi with [hz] shifting [x] using
    [subst_argmax,subst_inst2,subst_scalarZero,subst_rationalEq]
  have h := sq_le_zero_implies_eq_zero
    (rationalLE_congr (.eqRefl _) (multiply_eq_zero_right hz) (upper f x' hi))
  exact (normalize_fixed_point _ (hf.allOpen.wk.impE hi)).eqSymm.eqTrans
    ((recode_eq_of_rationalEq h).eqTrans
      (normalize_fixed_point scalarZero (normalize_well_formed _ _ (le_refl one))))

theorem all_zero (f : PTm 2) (x : PTm n)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ wellFormed (inst2 f (var 0) (Syn.shift x))))
    (hz : Γ ⊢[PRAAx] inst2 f (argmax f N x) x ≐ scalarZero) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 f (var 0) (Syn.shift x) ≐ scalarZero) :=
  all_zero_of_value f x hf (rationalEq_of_eq hz)

/-- Either the maximum square can be cancelled, or every original code is zero. -/
theorem positive_or_zero (f : PTm 2) (x : PTm n)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ wellFormed (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] (nonzero (inst2 f (argmax f N x) x) ⋏
      positive (multiply (inst2 f (argmax f N x) x) (inst2 f (argmax f N x) x))) ⋎
      Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 f (var 0) (Syn.shift x) ≐ scalarZero) := by
  ipra_cases (nonzero_or_rationalEq_zero (inst2 f (argmax f N x) x)) as [hp,hz] with [hf]
  · exact .orI₁ (.andI hp (positive_square_of_nonzero hp))
  · exact .orI₂ (all_zero_of_value f x hf hz)

#print axioms subst_argmax
#print axioms in_range
#print axioms upper
#print axioms dominates
#print axioms all_zero_of_value
#print axioms all_zero
#print axioms positive_or_zero

end LeanProofs.IPRA.Analysis.RationalSquareMaximum

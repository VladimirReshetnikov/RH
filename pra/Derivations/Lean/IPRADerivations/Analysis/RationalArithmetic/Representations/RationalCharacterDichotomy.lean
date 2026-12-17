import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalCharacterTest

/-! # Testing a rational character at a prescribed difference

Either the original difference vanishes, or scaling by the target
divided by the difference attains the target. Taking the target
to be one half suffices for a sign test. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.RationalCharacterTest

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (multiply_add multiply_negative add_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply negative)
open RationalDivision
open RationalIntegerNormalization (normalize_unit_denominator)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def halfTurn : PTm n := reciprocal (natCode two)

ipra_subst halfTurn [subst_reciprocal,subst_natCode]

theorem difference_cases (a b t : PTm n) :
    let s := divide t (subtract a b)
    Γ ⊢[PRAAx] denominatorOf (subtract a b) ≐ one ⋎
      rationalEq (subtract (multiply s a) (multiply s b)) t := by
  intro s
  let x := subtract a b
  have scale := (multiply_add (Γ := Γ) s a (negative b)).eqTrans
    (add_congr (.eqRefl _) (multiply_negative s b))
  ipra_rcases lt_or_le zero (zabs (numeratorOf x)) as pos | nil
  · exact .orI₂ (rationalEq_trans (rationalEq_of_eq
      (scale.wk.eqSymm.eqTrans (multiply_divide_cancel t x pos))) (rationalEq_recode t))
  have diff := rationalEq_zero_of_zabs_eq_zero (le_antisymm nil (zero_le _))
  have eq := add_rationalEq_congr diff (rationalEq_refl b)
  have same := (add_subtract_cancel a b).eqSymm.eqTrans (eq.eqTrans (add_zero_left b))
  have ab := rationalEq_trans (rationalEq_symm (rationalEq_recode _))
    (rationalEq_trans (rationalEq_of_eq same) (rationalEq_recode _))
  have z := (subtract_rationalEq_congr ab (rationalEq_refl b)).eqTrans (subtract_self b)
  exact .orI₁ ((congrSucc (congrSnd z)).eqTrans (normalize_unit_denominator (ZT.ofNat zero)))

#print axioms difference_cases

end LeanProofs.IPRA.Analysis.RationalCharacterTest

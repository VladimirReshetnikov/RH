import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPositiveCover

/-! # The positive cover of zero or one is the fraction one over one -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPositiveCover

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open RationalDivision (rationalEq_refl zabs_eq_zero_of_rationalEq_zero)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalIntegerNormalization (normalize_unit_denominator normalize_preserves_value)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cover_zero : Γ ⊢[PRAAx] top (scalarZero : PTm n) ≐ one ⋏ bottom scalarZero ≐ one :=
  zero_parts (zabs_eq_zero_of_rationalEq_zero (rationalEq_refl _))

theorem scalar_one_parts : Γ ⊢[PRAAx]
    zabs (numeratorOf (scalarOne : PTm n)) ≐ one ⋏ denominatorOf scalarOne ≐ one := by
  have d : Γ ⊢[PRAAx] denominatorOf (scalarOne : PTm n) ≐ one :=
    normalize_unit_denominator _
  have value : ZT.toZ Γ (numeratorOf (scalarOne : PTm n)) = ZT.toZ Γ (ZT.ofNat one) := by
    have e := ZT.toZ_eq (normalize_preserves_value (Γ := Γ) (ZT.ofNat one) one (le_refl one))
    unfold scalarOne at d ⊢
    simp only [ZT.toZ_mul,ZT.toZ_ofNat,natEq d,Q.mk_one,map_one,mul_one] at e ⊢
    exact e.symm
  exact .andI ((zabs_congr value).eqTrans (zabs_ofNat one)) d

theorem cover_one : Γ ⊢[PRAAx] top (scalarOne : PTm n) ≐ one ⋏ bottom scalarOne ≐ one := by
  have a := (scalar_one_parts (Γ := Γ)).andE₁
  have d := (scalar_one_parts (Γ := Γ)).andE₂
  have h := positive_parts (le_congr (.eqRefl _) a.eqSymm (le_refl one))
  exact .andI (h.andE₁.eqTrans a) (h.andE₂.eqTrans d)

#print axioms scalar_one_parts
#print axioms cover_zero
#print axioms cover_one

end LeanProofs.IPRA.Analysis.RationalPositiveCover

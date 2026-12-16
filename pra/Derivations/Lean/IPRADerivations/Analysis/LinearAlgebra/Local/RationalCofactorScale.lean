import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralAdjugateAux

/-! # Absolute integral scalars and matrix scaling

For a denominator-one rational, scaling by the magnitude of its numerator
is either scaling by the rational itself or negating that product. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralAdjugate

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open PairedDiscriminants (magnitude)
open RationalAlgebra (multiply_negative multiply_commutative)
open RationalArgmin (rationalEq denominator_positive)
open RationalArithmetic (negative negative_guard negative_value recode_guard recode_value)
open RationalBlockTriangular (matNeg)
open RationalDivision (rationalEq_of_eq rationalEq_recode rationalEq_trans rationalEq_negative_congr
  multiply_one_right)
open RationalGaussianEmbedding (scalarOne)
open RationalLocalExceptional (matNeg_eq_scaleMat)
open RationalLocalInversion (scaleMat scaleMat_scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalNormalForm (normalize_well_formed)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem abs_sign (z : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (zabs z)) z ⋎ ZT.eq (ZT.ofNat (zabs z)) (-z) := by
  ipra_rcases le_total z.neg z.pos as h | h
  · refine .orI₁ ?_
    change _ ⊢[PRAAx] monus z.pos z.neg + monus z.neg z.pos + z.neg ≐ z.pos + zero
    ipra_lc (natEq h) - (natEq (eq_add_of_le h))
  · refine .orI₂ ?_
    change _ ⊢[PRAAx] monus z.pos z.neg + monus z.neg z.pos + z.pos ≐ z.neg + zero
    ipra_lc (natEq h) - (natEq (eq_add_of_le h))

theorem magnitude_sign {x : PTm n} (den : Γ ⊢[PRAAx] denominatorOf x ≐ one) :
    Γ ⊢[PRAAx] rationalEq (natCode (magnitude x)) x ⋎
      rationalEq (natCode (magnitude x)) (negative x) := by
  have wf := normalize_well_formed (Γ := Γ) (ZT.ofNat (magnitude x)) one (le_refl _)
  ipra_rcases abs_sign (numeratorOf x) as h | h with [den,wf]
  · refine .orI₁ (rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_recode _))
    apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ wf (recode_guard x)
      (natCode_represents _) (recode_value x) (le_refl _) (denominator_positive x)
    apply ZT.derive
    rw [magnitude, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq h, ZT.toZ_ofNat, Q.sound den, ZT.toZ_ofNat]
  · refine .orI₂ (rationalEq_of_eq ?_)
    apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ wf (negative_guard x)
      (natCode_represents _) (negative_value x) (le_refl _) (denominator_positive x)
    apply ZT.derive
    rw [magnitude, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq h, ZT.toZ_ofNat, Q.sound den, ZT.toZ_ofNat]

theorem negative_scale (x A m k : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (negative x) A m k) (matNeg (scaleMat x A m k) m k) m k := by
  refine matEq_symm (matEq_trans (matNeg_eq_scaleMat _ _ _)
    (matEq_trans (scaleMat_scaleMat _ _ _ _ _) (scaleMat_congr_matEq ?_ (matEq_refl _ _ _))))
  exact rationalEq_trans (rationalEq_of_eq ((multiply_commutative _ _).eqTrans (multiply_negative _ _)))
    (rationalEq_negative_congr (rationalEq_trans (rationalEq_of_eq (multiply_one_right x))
      (rationalEq_recode x)))

#print axioms magnitude_sign
#print axioms negative_scale

end LeanProofs.IPRA.Analysis.RationalIntegralAdjugate

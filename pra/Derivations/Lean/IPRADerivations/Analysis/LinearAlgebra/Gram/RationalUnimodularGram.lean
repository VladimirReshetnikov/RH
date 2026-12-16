import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonIndex
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Absolute Gram determinant of a unimodular family

Integral changes with integral inverses have determinant of absolute
value one. The resulting Gram identity requires no sign or invertibility
assumption on the metric. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.RationalUnimodularGram

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open GaussianRationalL1 (scalarAbs scalar_abs_represents)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply natCode_represents)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_mul abs_congr abs_split)
open RationalArgmin (rationalEq)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq
  rationalEq_multiply_congr rationalEq_recode multiply_one_left)
open RationalGramFactors (disc)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_id_basis determinant_metricGram_right_factor)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (natCode_inj)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)
open private same_fraction from
  IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem abs_one : Γ ⊢[PRAAx] rationalEq (scalarAbs (natCode one)) (natCode one) :=
  rationalEq_trans (same_fraction (le_refl one)
    (scalar_abs_represents _ _ _ (natCode_represents one))
    (natCode_represents (zabs (ZT.ofNat one)))) (rationalEq_of_eq (natCode_congr (zabs_ofNat one)))

private theorem abs_integer (x : PTm n) (den : Γ ⊢[PRAAx] denominatorOf x ≐ one) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs x) (natCode (magnitude x)) := by
  apply rationalEq_of_eq
  change Γ ⊢[PRAAx] normalize (ZT.ofNat (magnitude x)) (denominatorOf x) ≐ normalize (ZT.ofNat (magnitude x)) one
  ipra_congr (normalize (ZT.ofNat (var 0)) (var 1) : PTm 2) with [.eqRefl (magnitude x),den]
    using [subst_normalize]

private theorem left_unit {x y : PTm n} (h : Γ ⊢[PRAAx] x*y ≐ one) : Γ ⊢[PRAAx] x ≐ one := by
  have pos := le_congr h (.eqRefl _) (le_refl _)
  exact le_antisymm (le_congr (Common.mul_one_right x) h
    (mul_le_mul_left x (OrderTactics.one_le_of_mul_right pos))) (OrderTactics.one_le_of_mul_left pos)

theorem abs_det (W L b : PTm n)
    (iw : Γ ⊢[PRAAx] integerMatrix W b) (il : Γ ⊢[PRAAx] integerMatrix L b)
    (inv : Γ ⊢[PRAAx] matEq (matMul W L b b b) (identityMat b) b b) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant W b)) (natCode one) := by
  have w := abs_integer _ (determinant_denominator_one W b iw)
  have l := abs_integer _ (determinant_denominator_one L b il)
  have unit := rationalEq_trans (rationalEq_symm (determinant_matMul (Γ := Γ) W L b))
    (rationalEq_trans (determinant_congr_matEq _ _ _ inv) (determinant_identityMat b))
  have prod := rationalEq_trans (abs_mul (Γ := Γ) (determinant W b) (determinant L b))
    (rationalEq_trans (rationalEq_multiply_congr w l) (rationalEq_of_eq (natCode_multiply _ _)))
  have eq := natCode_inj (rationalEq_trans (rationalEq_symm prod)
    (rationalEq_trans (abs_congr unit) abs_one))
  exact rationalEq_trans w (rationalEq_of_eq (natCode_congr (left_unit eq)))

theorem abs_gram (H W L b : PTm n)
    (iw : Γ ⊢[PRAAx] integerMatrix W b) (il : Γ ⊢[PRAAx] integerMatrix L b)
    (inv : Γ ⊢[PRAAx] matEq (matMul W L b b b) (identityMat b) b b) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (disc H W b b)) (scalarAbs (determinant H b)) := by
  have w := abs_det W L b iw il inv
  have gram := metricGram_congr_matEq (matEq_refl (Γ := Γ) H b b) (matEq_symm (matMul_id_left W b b))
  have split := abs_split (rationalEq_trans (determinant_congr_matEq _ _ b gram)
    (determinant_metricGram_right_factor H (identityMat b) W b b))
  have base := abs_congr (determinant_congr_matEq _ _ b (metricGram_id_basis (Γ := Γ) H b))
  have sq := rationalEq_trans (rationalEq_multiply_congr w w)
    (rationalEq_of_eq ((natCode_multiply one one).eqTrans (natCode_congr (one_mul one))))
  exact rationalEq_trans split (rationalEq_trans (rationalEq_multiply_congr sq base)
    (rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _)))

#print axioms abs_det
#print axioms abs_gram

end LeanProofs.IPRA.Analysis.RationalUnimodularGram

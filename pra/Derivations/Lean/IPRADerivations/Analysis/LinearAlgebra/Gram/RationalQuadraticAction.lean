import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticRowAgreement
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticNormPair
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoByTwoGram

/-! # Faithful multiplication matrices of a quadratic order

Use the power basis 1, ω for ω² = a + bω. Reading just the first
column recovers both signed coefficients. The matrices respect sums
and products for arbitrary quadratic parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra
open LeanProofs.IPRA.Algebra
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalBlockTriangular (matAdd zeroMat zeroMat_at)
open RationalGaussianEmbedding (scalarZero)
open RationalIntegerNormalization (normalize)
open RationalMatrixAlgebra
open RationalSignedInteger (normalize_one_congr normalize_one_add)
open RationalTwoByTwo
open private normalized_dot from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticNormPair
open private eq_of_normalized from IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticRowAgreement

variable {n : ℕ} {Γ : List (Fm PTm n)} {v w : QT n}

theorem normAction_congr (a b : ZT n) (e : Γ ⊢[PRAAx] QT.eqFm v w) :
    Γ ⊢[PRAAx] normAction a b v ≐ normAction a b w := by
  have hi : Γ ⊢[PRAAx] ZT.eq (a*v.im) (a*w.im) := by
    ipra_lc ZT.toZ Γ a * ZT.toZ_eq e.andE₂
  have lo : Γ ⊢[PRAAx] ZT.eq (v.re+b*v.im) (w.re+b*w.im) := by
    ipra_lc ZT.toZ_eq e.andE₁ + ZT.toZ Γ b * ZT.toZ_eq e.andE₂
  unfold normAction
  ipra_congr_app square [normalize_one_congr e.andE₁, normalize_one_congr hi,
    normalize_one_congr e.andE₂, normalize_one_congr lo] using [subst_square]

theorem normAction_first {a b c d : ZT n}
    (re : Γ ⊢[PRAAx] rationalEq (cell (normAction a b v) zero zero)
      (cell (normAction c d w) zero zero))
    (im : Γ ⊢[PRAAx] rationalEq (cell (normAction a b v) one zero)
      (cell (normAction c d w) one zero)) :
    Γ ⊢[PRAAx] QT.eqFm v w :=
  .andI (eq_of_normalized (rationalEq_congr (at00 _ _ _ _) (at00 _ _ _ _) re))
    (eq_of_normalized (rationalEq_congr (at10 _ _ _ _) (at10 _ _ _ _) im))

theorem normAction_reflect {a b c d : ZT n}
    (e : Γ ⊢[PRAAx] matEq (normAction a b v) (normAction c d w) two two) :
    Γ ⊢[PRAAx] QT.eqFm v w :=
  normAction_first (matEq_at e low low) (matEq_at e high low)

theorem normAction_iff (a b : ZT n) (v w : QT n) :
    Γ ⊢[PRAAx] Fm.iff (matEq (normAction a b v) (normAction a b w) two two) (QT.eqFm v w) :=
  .iffI (.impI (normAction_reflect .hyp0)) (.impI (matEq_of_eq (normAction_congr a b .hyp0)))

theorem normAction_zero (a b : ZT n) :
    Γ ⊢[PRAAx] matEq (normAction a b QT.zero) (zeroMat two two) two two := by
  unfold normAction
  apply of_entries
  · exact (at00 _ _ _ _).eqTrans (zeroMat_at _ _ _ _ low low).eqSymm
  · refine (at01 _ _ _ _).eqTrans (Prf.eqTrans ?_ (zeroMat_at _ _ _ _ low high).eqSymm)
    apply normalize_one_congr
    ipra_lc [QT.zero]
  · exact (at10 _ _ _ _).eqTrans (zeroMat_at _ _ _ _ high low).eqSymm
  · refine (at11 _ _ _ _).eqTrans (Prf.eqTrans ?_ (zeroMat_at _ _ _ _ high high).eqSymm)
    apply normalize_one_congr
    ipra_lc [QT.zero]

theorem normAction_add (a b : ZT n) (v w : QT n) :
    Γ ⊢[PRAAx] matEq (matAdd (normAction a b v) (normAction a b w) two two)
      (normAction a b (QT.add v w)) two two := by
  unfold normAction
  apply sum_square
  · exact normalize_one_add _ _
  · refine (normalize_one_add _ _).eqTrans (normalize_one_congr ?_)
    ipra_lc [QT.add]
  · exact normalize_one_add _ _
  · refine (normalize_one_add _ _).eqTrans (normalize_one_congr ?_)
    ipra_lc [QT.add]

theorem normAction_mul (a b : ZT n) (v w : QT n) :
    Γ ⊢[PRAAx] matEq (matMul (normAction a b v) (normAction a b w) two two two)
      (normAction a b (QT.mul a b v w)) two two := by
  unfold normAction
  apply RationalTwoByTwo.product <;> apply normalized_dot <;> ipra_lc [QT.mul]

#print axioms normAction_congr
#print axioms normAction_first
#print axioms normAction_reflect
#print axioms normAction_iff
#print axioms normAction_zero
#print axioms normAction_add
#print axioms normAction_mul

end LeanProofs.IPRA.Analysis.RationalQuadratic

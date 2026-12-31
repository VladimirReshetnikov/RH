import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticRowRecovery
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticBlockProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticConjugates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoByTwoFixedLine

/-! # Reading a quadratic multiplication operator at the unit

For a denominator-one rational, reading the signed numerator is inverse
to normalization up to signed equality. Apply this coordinatewise to the
first column. Commutation with the companion determines the other column. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalArithmetic (recode recode_equal)
open RationalDivision (rationalEq_symm)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalMatrixAlgebra
open RationalRepresentationOrder (represents_numerator_of_denominator_one zt_eq_of_rationalEq_repr)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalSignedInteger

theorem numerator_iff {q : PTm n} (a : ZT n) (h : Γ ⊢[PRAAx] denominatorOf q ≐ one) :
    Γ ⊢[PRAAx] Fm.iff (ZT.eq (numeratorOf q) a) (rationalEq q (normalize a one)) := by
  have e := recode_equal (Γ := Γ) q
  unfold recode at e
  ipra_rw [h] at e using [subst_rationalEq,subst_normalize]
  refine .iffI (.impI ?_) (.impI ?_)
  · exact rationalEq_congr (.eqRefl _) (normalize_one_congr .hyp0) (rationalEq_symm e.wk)
  · have e : (rationalEq q (normalize a one) :: Γ) ⊢[PRAAx] rationalEq q (normalize a one) := .hyp0
    have p := zt_eq_of_rationalEq_repr (represents_numerator_of_denominator_one h.wk)
      (normalize_preserves_value a one (le_refl one)) e
    ipra_zlc p

#print axioms numerator_iff

end RationalSignedInteger

namespace RationalQuadratic

open RationalCyclicAction (commutes)
open RationalIntegralBlocks (integerRect integer_at)
open RationalSignedInteger (numerator_iff)
open RationalStarAlgebraTraceForm (colOfMat_at matMul_stdCol)
open RationalTwoByTwo

variable {A t : PTm n} {v : QT n}

def readPair (x y : PTm n) : QT n := ⟨numeratorOf x,numeratorOf y⟩

theorem readPair_iff {x y : PTm n} (v : QT n) (hx : Γ ⊢[PRAAx] denominatorOf x ≐ one)
    (hy : Γ ⊢[PRAAx] denominatorOf y ≐ one) :
    Γ ⊢[PRAAx] Fm.iff (QT.eqFm (readPair x y) v)
      (rationalEq x (normalize v.re one) ⋏ rationalEq y (normalize v.im one)) := by
  have a := numerator_iff v.re hx
  have b := numerator_iff v.im hy
  exact .iffI (.impI (.andI (a.wk.iffMp Prf.hyp0.andE₁) (b.wk.iffMp Prf.hyp0.andE₂)))
    (.impI (.andI (a.wk.iffMpr Prf.hyp0.andE₁) (b.wk.iffMpr Prf.hyp0.andE₂)))

theorem normAction_of_first (e : Γ ⊢[PRAAx] commutes (companion t) A two)
    (re : Γ ⊢[PRAAx] rationalEq (cell A zero zero) (normalize v.re one))
    (im : Γ ⊢[PRAAx] rationalEq (cell A one zero) (normalize v.im one)) :
    Γ ⊢[PRAAx] matEq A (normAction (-ZT.ofNat t) (ZT.ofNat one) v) two two := by
  refine matEq_trans ?_ (matEq_symm (normAction_regular t v))
  refine matEq_symm (regular (companion_column t) e
    (matEq_trans ?_ (matEq_symm (matMul_stdCol _ _ _ _ low))))
  apply column_eq
  · exact rationalEq_congr (colOfMat_at _ _ _ _ low).eqSymm
      ((colOfMat_at _ _ _ _ low).eqTrans (at00 _ _ _ _)).eqSymm re
  · exact rationalEq_congr (colOfMat_at _ _ _ _ high).eqSymm
      ((colOfMat_at _ _ _ _ high).eqTrans (at10 _ _ _ _)).eqSymm im

theorem read_first_iff (v : QT n) (e : Γ ⊢[PRAAx] commutes (companion t) A two)
    (h : Γ ⊢[PRAAx] integerRect A two one) :
    Γ ⊢[PRAAx] Fm.iff (QT.eqFm (readPair (cell A zero zero) (cell A one zero)) v)
      (matEq A (normAction (-ZT.ofNat t) (ZT.ofNat one) v) two two) := by
  have read := readPair_iff v (integer_at h low (le_refl one)) (integer_at h high (le_refl one))
  refine .iffI (.impI ?_) (.impI ?_)
  · exact normAction_of_first e.wk (read.wk.iffMp .hyp0).andE₁ (read.wk.iffMp .hyp0).andE₂
  · exact read.wk.iffMpr (.andI
      (rationalEq_congr (.eqRefl _) (at00 _ _ _ _) (matEq_at .hyp0 low low))
      (rationalEq_congr (.eqRefl _) (at10 _ _ _ _) (matEq_at .hyp0 high low)))

#print axioms readPair_iff
#print axioms normAction_of_first
#print axioms read_first_iff

end RationalQuadratic
end LeanProofs.IPRA.Analysis

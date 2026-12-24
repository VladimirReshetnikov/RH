import IPRADerivations.Foundations.SignedLexEntries
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightTriangle
import IPRADerivations.Core.IntegerEquality

/-! # Signed comparisons on integral columns

Denominator one turns each cross product in rational equality into
the corresponding numerator. A common positive natural dilation preserves
and reflects all comparisons of these signed coordinates. -/

set_option autoImplicit false
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalColumnComparison

open_ipra
open LeanProofs.IPRA.Foundations.SignedLex
open LeanProofs.IPRA.IntOrder (zle_congr_eq zle_scale zle_scale_cancel zle_antisym)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (left subst_rationalEq)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at)
open RationalMatrixAlgebra (matEq matEqRow matEq_at)
open RationalMatrixScaling (scaleMat scaleMat_at)
open RationalRepresentationOrder (represents_numerator_of_denominator_one)
open RationalRepresentations (represents_multiply scalar_congr)
open RationalSignedInteger (natCode natCode_represents)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open private read_value from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightTriangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y d i q : PTm n}

def coord (X i : PTm n) := numeratorOf (cell X i zero)

ipra_subst coord [subst_numeratorOf,subst_cell]

def reader : ZT 2 := coord (var 1) (var 0)

theorem entry_reader (X i : PTm n) : entry reader X i = coord X i := by
  have e : ZT.subst ![i,X] reader = coord X i := by
    simp only [reader,subst_coord,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact e

theorem agree_coord (h : Γ ⊢[PRAAx] agree reader X Y d) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] ZT.eq (coord X i) (coord Y i) := by
  rw [← entry_reader, ← entry_reader Y i]
  exact agree_at h hi

private theorem left_at (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] left (cell X i zero) (cell Y i zero) ≐ (coord X i).pos + (coord Y i).neg :=
  congrAdd ((congrMul (.eqRefl _) (integer_at iy hi (le_refl one))).eqTrans (Common.mul_one_right _))
    ((congrMul (.eqRefl _) (integer_at ix hi (le_refl one))).eqTrans (Common.mul_one_right _))

theorem coord_eq (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (eq : Γ ⊢[PRAAx] matEq X Y d one)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] ZT.eq (coord X i) (coord Y i) :=
  ipra_chain [← left_at ix iy hi, matEq_at eq hi (le_refl one), left_at iy ix hi]

theorem matEq_of_coord_eq (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (h : Γ ⊢[PRAAx] agree reader X Y d) :
    Γ ⊢[PRAAx] matEq X Y d one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [ix,iy,h] using [subst_integerRect,subst_agree,subst_cell,subst_rationalEq]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell,subst_rationalEq]
  exact ipra_chain [left_at ix iy hi, agree_coord h hi, ← left_at iy ix hi]

theorem coord_scale (q : PTm n) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] ZT.eq (coord (scaleMat (natCode q) X d one) i)
      (ZT.ofNat q * coord X i) := by
  have hx := represents_numerator_of_denominator_one (integer_at ix hi (le_refl one))
  have product := represents_multiply _ _ _ _ _ _ (natCode_represents q) hx
  exact ZT.derive (read_value (integer_at (integer_scale q ix) hi (le_refl one))
    (scalar_congr (.eqRefl _) (ZT.eq_refl _) (one_mul _) product)
    (scaleMat_at _ _ _ _ _ _ hi (le_refl one)))

theorem scale_le_iff (hq : Γ ⊢[PRAAx] le one q) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] Fm.iff
      (zle (coord (scaleMat (natCode q) X d one) i) (coord (scaleMat (natCode q) Y d one) i))
      (zle (coord X i) (coord Y i)) := by
  have a := coord_scale q ix hi
  have b := coord_scale q iy hi
  exact Prf.iffI
    (.impI (zle_scale_cancel hq.wk (zle_congr_eq a.wk b.wk Prf.hyp0)))
    (.impI (zle_congr_eq (ZT.eq_symm a.wk) (ZT.eq_symm b.wk) (zle_scale q Prf.hyp0)))

theorem scale_eq_iff (hq : Γ ⊢[PRAAx] le one q) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] Fm.iff
      (ZT.eq (coord (scaleMat (natCode q) X d one) i) (coord (scaleMat (natCode q) Y d one) i))
      (ZT.eq (coord X i) (coord Y i)) := by
  have a := scale_le_iff hq ix iy hi
  have b := scale_le_iff hq iy ix hi
  exact Prf.iffI
    (.impI (zle_antisym (a.wk.iffMp (Order.le_of_eq Prf.hyp0))
      (b.wk.iffMp (Order.le_of_eq (ZT.eq_symm Prf.hyp0)))))
    (.impI (zle_antisym (a.wk.iffMpr (Order.le_of_eq Prf.hyp0))
      (b.wk.iffMpr (Order.le_of_eq (ZT.eq_symm Prf.hyp0)))))

#print axioms subst_coord
#print axioms entry_reader
#print axioms agree_coord
#print axioms coord_eq
#print axioms matEq_of_coord_eq
#print axioms coord_scale
#print axioms scale_le_iff
#print axioms scale_eq_iff

end LeanProofs.IPRA.Analysis.RationalColumnComparison

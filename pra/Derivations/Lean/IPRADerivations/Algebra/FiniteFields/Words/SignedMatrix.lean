import IPRADerivations.Algebra.FiniteFields.Words.ScanMatrix
import IPRADerivations.Algebra.FiniteFields.Words.SignedEvaluation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalSelectors

/-! # Matrix of the evaluation A(x) + b C(x)

Concatenate the two scan matrices. A packed column of height 2L
splits into the L coefficients of A followed by those of C. The
result is exactly the field word in the polynomial basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8600

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField (valid pos signedValue)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open private padd_widen from IPRADerivations.Algebra.PolynomialWords.ReducedProduct

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H x b L X : PTm n}

def signedMatrix (p d H x b L : PTm n) :=
  horizontal p d L (scanMatrix p d H x one L) (scanMatrix p d H x b L)

ipra_subst signedMatrix [subst_horizontal,subst_scanMatrix]

theorem signed_matrix_lt (x b L : PTm n) (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] lt (signedMatrix p d H x b L) (size p d (two*L)) := by
  have split : Γ ⊢[PRAAx] two*L ≐ L+L := by ipra_ring
  exact horizontal_lt split (scan_matrix_lt x one L h) (scan_matrix_lt x b L h)

theorem column_field_sum {a c : PTm n} (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hc : Γ ⊢[PRAAx] lt c (pw p d)) :
    Γ ⊢[PRAAx] add p d one a c ≐ WordField.plus p d a c := by
  unfold add
  ipra_rw [one_mul] using [WordTranslations.subst_plus]
  exact padd_widen p d _ a c (pos h) (WordField.fits d) ha hc

theorem signed_matrix_action (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d)) (L A C : PTm n) :
    Γ ⊢[PRAAx] mul p d (two*L) one (signedMatrix p d H x b L) (vertical p L L one A C) ≐
      signedValue p d H x b A C L := by
  have split : Γ ⊢[PRAAx] two*L ≐ L+L := by ipra_ring
  have fit := WordField.OrbitRead.scan_lt h x A L L
  have left := (scan_matrix_action h hx (WordField.identity h).andE₁ L A).eqTrans
    (WordField.left_one h fit)
  have right := scan_matrix_action h hx hb L C
  exact (mul_horizontal_vertical _ _ _ _ (pos h) split (scan_matrix_lt x one L h)).eqTrans
    ((add_eq _ _ _ left right).eqTrans (column_field_sum h fit (WordField.bound h _ _)))

theorem signed_matrix_column (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (hX : Γ ⊢[PRAAx] lt X (size p (two*L) one)) :
    Γ ⊢[PRAAx] mul p d (two*L) one (signedMatrix p d H x b L) X ≐
      signedValue p d H x b (upperPart p L L one X) (lowerPart p L L one X) L := by
  have split : Γ ⊢[PRAAx] two*L ≐ L+L := by ipra_ring
  exact (mul_eq _ _ _ _ (.eqRefl _) (vertical_parts (pos h) split hX).eqSymm).eqTrans
    (signed_matrix_action h hx hb L _ _)

#print axioms signed_matrix_lt
#print axioms column_field_sum
#print axioms signed_matrix_action
#print axioms signed_matrix_column

end LeanProofs.IPRA.Algebra.FiniteFields

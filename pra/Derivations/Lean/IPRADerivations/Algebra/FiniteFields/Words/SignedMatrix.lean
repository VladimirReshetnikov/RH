import IPRADerivations.Algebra.FiniteFields.Words.ScanMatrix
import IPRADerivations.Algebra.FiniteFields.Words.SignedEvaluation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalSelectors

/-! # Matrix of the evaluation A(x) + b C(x)

Concatenate the two scan matrices. A packed column of height 2L
splits into the L coefficients of A followed by those of C. The
result is exactly the residue word in the polynomial basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8600

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField (valid pos signedValue)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open private padd_widen from IPRADerivations.Algebra.PolynomialWords.ReducedProduct

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H x b L X q : PTm n}

def signedMatrix (p d H x b L : PTm n) :=
  horizontal p d L (scanMatrix p d H x one L) (scanMatrix p d H x b L)

ipra_subst signedMatrix [subst_horizontal,subst_scanMatrix]

theorem signed_matrix_lt_of_pos (d J X B L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (signedMatrix q d J X B L) (size q d (two*L)) := by
  have split : Γ ⊢[PRAAx] two*L ≐ L+L := by ipra_ring
  exact horizontal_lt split (scan_matrix_lt_of_pos d J X one L hq)
    (scan_matrix_lt_of_pos d J X B L hq)

theorem signed_value_lt_of_bounds (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hH : Γ ⊢[PRAAx] lt H (pw p d)) (x b A C L : PTm n) :
    Γ ⊢[PRAAx] lt (signedValue p d H x b A C L) (pw p d) :=
  padd_low (le_trans Common.one_le_two hp) (scan_lt_of_bounds hp hd hH x A L L)
    (monic_mul_lt b (WordField.OrbitRead.scan p d H x C L L) hp hH) (WordField.fits d)

theorem column_sum_of_pos {a c : PTm n} (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hc : Γ ⊢[PRAAx] lt c (pw p d)) :
    Γ ⊢[PRAAx] add p d one a c ≐ WordField.plus p d a c := by
  unfold add
  ipra_rw [one_mul] using [WordTranslations.subst_plus]
  exact padd_widen p d _ a c hp (WordField.fits d) ha hc

theorem signed_matrix_action_of_bounds (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hH : Γ ⊢[PRAAx] lt H (pw p d)) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hb : Γ ⊢[PRAAx] lt b (pw p d)) (L A C : PTm n) :
    Γ ⊢[PRAAx] mul p d (two*L) one (signedMatrix p d H x b L) (vertical p L L one A C) ≐
      signedValue p d H x b A C L := by
  have split : Γ ⊢[PRAAx] two*L ≐ L+L := by ipra_ring
  have l := le_trans Common.one_le_two hp
  have fit := scan_lt_of_bounds hp hd hH x A L L
  have left := (scan_matrix_action_of_bounds hp hd hH hx (lt_of_lt_of_le hp (le_base_pw hd)) L A).eqTrans
    (monic_left_one hp hH fit)
  have right := scan_matrix_action_of_bounds hp hd hH hx hb L C
  exact (mul_horizontal_vertical _ _ _ _ l split (scan_matrix_lt_of_pos d H x one L l)).eqTrans
    ((add_eq _ _ _ left right).eqTrans (column_sum_of_pos l fit (monic_mul_lt _ _ hp hH)))

theorem signed_matrix_column_of_bounds (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hH : Γ ⊢[PRAAx] lt H (pw p d)) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hb : Γ ⊢[PRAAx] lt b (pw p d)) (hX : Γ ⊢[PRAAx] lt X (size p (two*L) one)) :
    Γ ⊢[PRAAx] mul p d (two*L) one (signedMatrix p d H x b L) X ≐
      signedValue p d H x b (upperPart p L L one X) (lowerPart p L L one X) L := by
  have split : Γ ⊢[PRAAx] two*L ≐ L+L := by ipra_ring
  have parts := vertical_parts (le_trans Common.one_le_two hp) split hX
  exact (mul_eq _ _ _ _ (.eqRefl _) parts.eqSymm).eqTrans
    (signed_matrix_action_of_bounds hp hd hH hx hb L _ _)

theorem signed_matrix_lt (x b L : PTm n) (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] lt (signedMatrix p d H x b L) (size p d (two*L)) :=
  signed_matrix_lt_of_pos d H x b L (pos h)

theorem column_field_sum {a c : PTm n} (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hc : Γ ⊢[PRAAx] lt c (pw p d)) :
    Γ ⊢[PRAAx] add p d one a c ≐ WordField.plus p d a c :=
  column_sum_of_pos (pos h) ha hc

theorem signed_matrix_action (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d)) (L A C : PTm n) :
    Γ ⊢[PRAAx] mul p d (two*L) one (signedMatrix p d H x b L) (vertical p L L one A C) ≐
      signedValue p d H x b A C L :=
  signed_matrix_action_of_bounds (WordField.base h) h.andE₂.andE₁ h.andE₂.andE₂.andE₁ hx hb L A C

theorem signed_matrix_column (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (hX : Γ ⊢[PRAAx] lt X (size p (two*L) one)) :
    Γ ⊢[PRAAx] mul p d (two*L) one (signedMatrix p d H x b L) X ≐
      signedValue p d H x b (upperPart p L L one X) (lowerPart p L L one X) L :=
  signed_matrix_column_of_bounds (WordField.base h) h.andE₂.andE₁ h.andE₂.andE₂.andE₁ hx hb hX

#print axioms signed_matrix_lt_of_pos
#print axioms signed_value_lt_of_bounds
#print axioms column_sum_of_pos
#print axioms signed_matrix_action_of_bounds
#print axioms signed_matrix_column_of_bounds
#print axioms signed_matrix_lt
#print axioms column_field_sum
#print axioms signed_matrix_action
#print axioms signed_matrix_column

end LeanProofs.IPRA.Algebra.FiniteFields

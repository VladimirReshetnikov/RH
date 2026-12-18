import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingMinorAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReferenceApart
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramApproximateInverse

/-! # Lower Gram bounds from selected rows

A bounded approximate right inverse on a single square submatrix
controls the full Gram determinant. The row indices are ordinary
sequence entries. We encode them as a word only inside the proof. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.GaussianGramEstimates

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.FiniteSetExponential (code code_lt ev_curry_of_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity_lookup subst_identity)
open GaussianBoundedInverseApartness (lower_near_one)
open GaussianCharacteristicFactorBounds (entryDistances)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual equal_values_of_recode_equal)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr)
open GaussianScalarIdentityDeterminant (identityTable)
open GaussianTranslatedNonconstant (recode_congr recode_canonical recode_eq)
open SpreadOrthogonalProjector (gram)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at)
open TerminalRowIncreasing (increasingWordBit increasing_word_bit_reflection increasingRows
  increasingFrom increasing_at subst_increasingRows)
open TerminalRowMinor (rowMinor row_minor_at subst_rowMinor)
open TerminalRowMultiplicity (digitRows digit_rows_at subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {b P m Y X H D : PTm n}

private def rowBody : PTm 2 := entry (var 1) (var 0)

private def rowCode (P b m : PTm n) := code rowBody m b P

ipra_subst rowCode [subst_ap2,subst_pairT]

private theorem decode {i : PTm n} (hb : Γ ⊢[PRAAx] le one b)
    (hs : Γ ⊢[PRAAx] selectionIn P m b) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (digitRows b m (rowCode P b m)) i ≐ entry P i := by
  have read : inst2 rowBody i P = entry P i := by simp [inst2,rowBody]
  have bound : Γ ⊢[PRAAx] lt (inst2 rowBody i P) b := read.symm ▸ selection_in_at hs hi
  refine (digit_rows_at _ _ hi).eqTrans ?_
  simpa only [rowCode,read,digit] using ev_curry_of_lt rowBody (Common.pos_of_one_le hb) hi bound

private theorem increasing_code (hb : Γ ⊢[PRAAx] le one b)
    (hs : Γ ⊢[PRAAx] selectionIn P m b) (hi : Γ ⊢[PRAAx] increasingRows P m) :
    Γ ⊢[PRAAx] increasingWordBit b m (rowCode P b m) ≐ one := by
  refine (increasing_word_bit_reflection _ _ _).andE₂.impE ?_
  unfold increasingRows increasingFrom
  ipra_enter [hj,hij] with [hb,hs,hi] using
    [subst_entry,subst_digitRows,subst_rowCode,subst_selectionIn,subst_increasingRows]
  exact lt_congr (decode hb hs (lt_of_lt_of_le hij (le_of_lt hj))).eqSymm
    (decode hb hs hj).eqSymm (increasing_at _ _ hi hij hj)

private theorem selected_value (Y : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hs : Γ ⊢[PRAAx] selectionIn P m b) :
    Γ ⊢[PRAAx] GaussianReferenceGram.minorDet Y b m (rowCode P b m) ≐ scalarDet (rowMinor Y P m) m := by
  refine scalar_det_congr _ _ _ ?_
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [hb,hs] using
    [subst_valueEqual,subst_cell,subst_rowMinor,subst_digitRows,subst_rowCode,subst_selectionIn]
  exact value_equal_of_code ((row_minor_at _ _ hi hj).eqTrans
    ((recode_congr (cell_congr (.eqRefl _) (decode hb hs hi) (.eqRefl _))).eqTrans
      (row_minor_at _ _ hi hj).eqSymm))

theorem gram_of_selection (hb : Γ ⊢[PRAAx] le one b)
    (hs : Γ ⊢[PRAAx] selectionIn P m b) (hi : Γ ⊢[PRAAx] increasingRows P m)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] lower (scalarDet (rowMinor Y P m) m) one D) :
    Γ ⊢[PRAAx] lower (scalarDet (gram Y b m) m) one (D*D) :=
  GaussianReferenceGram.gram_of_minor Y b m (rowCode P b m) D hb
    (code_lt rowBody (Common.pos_of_one_le hb) _ _) (increasing_code hb hs hi) hd
    (lower_congr (selected_value Y hb hs).eqSymm (.eqRefl _) (.eqRefl _) h)

def inversePrice (m H : PTm n) := (two*detCap m H)*(two*detCap m H)

theorem gram_of_selected_inverse (hb : Γ ⊢[PRAAx] le one b)
    (hs : Γ ⊢[PRAAx] selectionIn P m b) (hi : Γ ⊢[PRAAx] increasingRows P m)
    (h : Γ ⊢[PRAAx] rightInverseTest (rowMinor Y P m) X m H) :
    Γ ⊢[PRAAx] le one (inversePrice m H) ⋏
      lower (scalarDet (gram Y b m) m) one (inversePrice m H) := by
  have hd : Γ ⊢[PRAAx] le one (two*detCap m H) :=
    Common.one_le_mul _ _ Common.one_le_two (le_add_left _ _)
  exact .andI (Common.one_le_mul _ _ hd hd)
    (gram_of_selection hb hs hi hd (inverse_floor _ _ _ _ h))

theorem gram_of_selected_identity (hb : Γ ⊢[PRAAx] le one b)
    (hs : Γ ⊢[PRAAx] selectionIn P m b) (hi : Γ ⊢[PRAAx] increasingRows P m)
    (h : Γ ⊢[PRAAx] entryDistances (rowMinor Y P m) (identityTable m) m one (tolerance m)) :
    Γ ⊢[PRAAx] lower (scalarDet (gram Y b m) m) one (two*two) :=
  gram_of_selection hb hs hi Common.one_le_two (lower_near_one _ (det_near_one _ _ h))

/-- The determinant program reads only the leading square of a tall matrix. -/
theorem gram_of_leading (hb : Γ ⊢[PRAAx] le one b) (hmb : Γ ⊢[PRAAx] le m b)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] lower (scalarDet Y m) one D) :
    Γ ⊢[PRAAx] lower (scalarDet (gram Y b m) m) one (D*D) := by
  let P := Foundations.RuntimePermutationWords.identity m
  have hs : Γ ⊢[PRAAx] selectionIn P m b := by
    unfold selectionIn
    ipra_enter [hi] with [hmb] using [P,subst_entry,subst_identity]
    exact lt_congr (identity_lookup _ _ hi).eqSymm (.eqRefl _) (lt_of_lt_of_le hi hmb)
  have inc : Γ ⊢[PRAAx] increasingRows P m := by
    unfold increasingRows increasingFrom
    ipra_enter [hj,hij] using [P,subst_entry,subst_identity]
    exact lt_congr (identity_lookup _ _ (lt_of_lt_of_le hij (le_of_lt hj))).eqSymm
      (identity_lookup _ _ hj).eqSymm hij
  have e : Γ ⊢[PRAAx] scalarDet (rowMinor Y P m) m ≐ scalarDet Y m := by
    refine scalar_det_congr _ _ _ ?_
    unfold scalarCellsEqual scalarRowEqual
    ipra_enter [hi,hj] using [P,subst_valueEqual,subst_cell,subst_rowMinor,subst_identity]
    apply equal_values_of_recode_equal
    refine (recode_congr (row_minor_at _ _ hi hj)).eqTrans ?_
    exact (recode_eq _ (recode_canonical _)).eqTrans
      (recode_congr (cell_congr (.eqRefl _) (identity_lookup _ _ hi) (.eqRefl _)))
  exact gram_of_selection hb hs inc hd (lower_congr e.eqSymm (.eqRefl _) (.eqRefl _) h)

theorem gram_of_leading_identity (hb : Γ ⊢[PRAAx] le one b) (hmb : Γ ⊢[PRAAx] le m b)
    (h : Γ ⊢[PRAAx] entryDistances Y (identityTable m) m one (tolerance m)) :
    Γ ⊢[PRAAx] lower (scalarDet (gram Y b m) m) one (two*two) :=
  gram_of_leading hb hmb Common.one_le_two (lower_near_one _ (det_near_one _ _ h))

#print axioms gram_of_leading
#print axioms gram_of_leading_identity
#print axioms gram_of_selection
#print axioms gram_of_selected_inverse
#print axioms gram_of_selected_identity

end LeanProofs.IPRA.Analysis.GaussianGramEstimates

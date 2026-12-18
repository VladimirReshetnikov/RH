import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianCharacteristicVariation

/-! # A polynomial determinant with one fixed column

We pad scalar cells on the left, giving an affine table of uniform degree
one. A raw scalar cell need not itself use canonical coding. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianColumnLinearity (insertColumn subst_insertColumn selected unchanged)
open GaussianPolynomialDeterminant (determinant determinant_length)
open GaussianPolynomialDeterminantTerms (cell subst_cell tableShape rowCells)
open GaussianRationalCharacteristicPolynomial (characteristicTable subst_characteristicTable
  shiftedTable subst_shiftedTable shifted_lookup table_lookup_at cell_evaluation cell_length)
open GaussianRationalFiberVandermonde (table table_lookup table_length table_row_length)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalMonicReduction (evaluate_congr singleton singleton_length singleton_evaluation)
open GaussianRationalPolynomialBuffers (leftPad pad_length pad_evaluation)
open GaussianRationalValueEquality (valueEqual value_equal_of_code recode_equal_iff subst_valueEqual)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalarRowEqual determinant_evaluation_specialization
  evaluated_lookup scalar_det_congr)
open GaussianTranslatedNonconstant (recode_congr recode_eq recode_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i j s : PTm n}

private def fixedBody : PTm 3 := leftPad (singleton (cell (var 2) (var 0) (var 1))) one
def fixedTable (B m : PTm n) := table fixedBody m m B
def mixed (A B m s : PTm n) := insertColumn (characteristicTable A m) (fixedTable B m) m s
def replacement (A B m s : PTm n) := determinant (mixed A B m s) m one

ipra_subst fixedTable
ipra_subst mixed
ipra_subst replacement

theorem fixed_cell (B : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (fixedTable B m) i j ≐ leftPad (singleton (cell B i j)) one := by
  simpa [fixedTable,fixedBody] using table_lookup fixedBody m m B i j hi hj

private theorem mixed_length (A B : PTm n) (hs : Γ ⊢[PRAAx] lt s m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] length (cell (mixed A B m s) i j) ≐ two := by
  ipra_cases eq_or_ne j s as [e,ne] with [hi,hj,hs]
  · ipra_rw [e] using [subst_length,subst_cell]
    exact (congrFst ((selected _ _ hi hs).eqTrans (fixed_cell B hi hs))).eqTrans
      ((pad_length _ _).eqTrans ((congrAdd (.eqRefl one) (singleton_length _)).eqTrans (by ipra_ring)))
  · exact (congrFst ((unchanged _ _ hi hj ne).eqTrans (table_lookup_at A _ _ _ hi hj))).eqTrans
      (cell_length _ _ _)

theorem mixed_shape (A B : PTm n) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] tableShape (mixed A B m s) m one := by
  unfold tableShape
  refine .andI (table_length _ _ _ _) (.andI ?_ ?_)
  · ipra_enter [hi] using [subst_mixed]
    exact table_row_length _ _ _ _ _ hi
  · ipra_enter [hi] with [hs] using [subst_mixed]
    unfold rowCells
    ipra_enter [hj] with [hs,hi] using [subst_mixed]
    exact mixed_length _ _ hs hi hj

private theorem mixed_value (A B z : PTm n) (hs : Γ ⊢[PRAAx] lt s m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] valueEqual (evaluate (cell (mixed A B m s) i j) z)
      (cell (insertColumn (shiftedTable A m z) B m s) i j) := by
  ipra_cases eq_or_ne j s as [e,ne] with [hi,hj,hs]
  · apply (recode_equal_iff _ _).iffMp
    ipra_rw [e] using [GaussianTranslatedNonconstant.subst_recode,subst_evaluate,subst_cell]
    have e' := (selected (characteristicTable A m) _ hi hs).eqTrans (fixed_cell B hi hs)
    exact (recode_congr ((evaluate_congr e' (.eqRefl z)).eqTrans
      ((pad_evaluation _ _ _).eqTrans (singleton_evaluation _ _)))).eqTrans
      ((recode_eq _ (recode_canonical _)).eqTrans (recode_congr (selected _ _ hi hs).eqSymm))
  · apply value_equal_of_code
    exact (evaluate_congr ((unchanged _ _ hi hj ne).eqTrans (table_lookup_at A _ _ _ hi hj))
      (.eqRefl z)).eqTrans ((cell_evaluation _ _ _ _).eqTrans
        ((shifted_lookup _ _ _ _ _ hi hj).eqSymm.eqTrans (unchanged _ _ hi hj ne).eqSymm))

theorem replacement_length (A B m s : PTm n) :
    Γ ⊢[PRAAx] length (replacement A B m s) ≐ succ m :=
  (determinant_length _ _ _).eqTrans (congrSucc (by ipra_ring))

theorem replacement_evaluation (A B z : PTm n) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] evaluate (replacement A B m s) z ≐
      scalarDet (insertColumn (shiftedTable A m z) B m s) m := by
  refine (determinant_evaluation_specialization _ _ _ _ (mixed_shape A B hs)).eqTrans
    (scalar_det_congr _ _ _ ?_)
  unfold scalarCellsEqual
  ipra_enter [hi] with [hs] using [subst_mixed,subst_insertColumn,subst_shiftedTable]
  unfold scalarRowEqual
  ipra_enter [hj] with [hs,hi] using [subst_mixed,subst_insertColumn,subst_shiftedTable]
  exact GaussianRationalValueEquality.value_equal_trans _ _ _
    (value_equal_of_code (evaluated_lookup _ _ _ _ _ hi hj)) (mixed_value _ _ _ hs hi hj)

#print axioms mixed_shape
#print axioms replacement_length
#print axioms replacement_evaluation

end LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation

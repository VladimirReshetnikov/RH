import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalReaderGramFloor
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarIndex
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicGramPrime
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarCompression
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialPadding

/-! # Constant rectangular frames over a monic quotient

Encode the columns of a rational matrix by constant polynomials and
pad the declared width. The norm of the resulting crossed Gram
determinant is the ordinary rational determinant to the degree of
the modulus. In particular the two tables may coincide, in which
case rational column rank suffices for nonvanishing. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalConstantFrame

open_ipra
open GaussianPolynomialDeterminant (determinant_length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalFiberVandermonde (table)
open GaussianRationalHorner (evaluate)
open GaussianRationalMonicReduction (constant_evaluation)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalValueEquality (value_equal_of_code)
open GaussianScalarDeterminant (evaluatedTable scalarCellsEqual scalarRowEqual scalar_det_congr
  determinant_evaluation_specialization)
open GaussianScalarDiagonalDeterminant (diagonal_det)
open GaussianTranslatedNonconstant (recode_eq)
open RationalArgmin (rationalEq)
open RationalConstantMatrix (buffer buffer_evaluation subst_buffer)
open RationalFullRankSolver (fullColumns)
open RationalGaussianEmbedding (embed embed_eq_iff embed_canonical embed_congr)
open RationalLocalClearing (gram_nonzero)
open RationalMatrixAlgebra
open RationalMonicAction (actions constant_action)
open RationalMonicConstantRows (constant_rows reduction)
open RationalMonicGramPrime (rational)
open RationalMonicRepresentation (norm_action)
open RationalMonicScalarNorm (norm)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable embedded_shape)
open RationalPolynomialDot (value evaluation)
open RationalPolynomialGaussianEmbedding (coefficients_length subst_coefficients)
open RationalPolynomialGram (gram subst_gram)
open RationalPolynomialPadding (pad subst_pad read_basis)
open RationalPrimeValuation (nonzero nonzero_power nonzero_iff_of_rationalEq)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)
open RationalScalarPowerGaussianEmbedding (power power_embedding)
open RationalScalarRows (rows shaped ready reduced residue residue_shape representative)
open RationalSquareComposition (det_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def body : PTm 3 := buffer (cell (fstT (var 2)) (var 0) (var 1)) (sndT (var 2))

def frame (A h k d : PTm n) := table body h k (pairT A d)

ipra_subst frame

theorem frame_at (A h k d i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (frame A h k d) i j ≐ buffer (cell A i j) d := by
  ipra_table hi hj [body]

theorem read_frame (A h k d z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] value (cell (pad (frame A h k d) d h k) i j) (d+d) z ≐ embed (cell A i j) :=
  (RationalPolynomialPadding.padded _ _ _ _ _ _ _ hi hj).eqTrans
    ((RationalPolynomialDot.congr (frame_at _ _ _ _ _ _ hi hj)).eqTrans (buffer_evaluation _ _ _))

def pairing (A B h k d : PTm n) :=
  gram (pad (frame A h k d) d h k) (pad (frame B h k d) d h k) (d+d) h k

def cross (A B h k : PTm n) := matMul (transpose A h k) B k h k

ipra_subst pairing [subst_gram,subst_pad,subst_frame]
ipra_subst cross [subst_matMul,subst_transpose]

theorem read_pairing (A B h k d z i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] value (cell (pairing A B h k d) i j) ((d+d)+(d+d)) z ≐
      embed (cell (cross A B h k) i j) := by
  unfold pairing cross
  refine (RationalPolynomialDot.congr (RationalPolynomialGram.lookup _ _ _ _ _ _ _ hi hj)).eqTrans ?_
  refine Prf.eqTrans ?_ (matMul_cell_embedding _ _ _ _ _ _ _ hi hj).eqSymm
  refine evaluation _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [ht] with [hi,hj] using [subst_matrix,subst_transpose,subst_pad,subst_frame]
  refine .andI ((matrix_lookup _ _ _ _ _ hi ht).eqTrans ?_)
    ((matrix_lookup _ _ _ _ _ ht hj).eqTrans (read_frame _ _ _ _ _ _ _ ht hj).eqSymm)
  exact (embed_congr (transpose_lookup _ _ _ _ _ hi ht)).eqTrans
    (read_frame _ _ _ _ _ _ _ ht hi).eqSymm

theorem determinant_at (A B h k d z : PTm n) :
    let D := (d+d)+(d+d)
    let P := embeddedTable (pairing A B h k d) k D
    Γ ⊢[PRAAx] evaluate (GaussianPolynomialDeterminant.determinant P k D) z ≐
      embed (determinant (cross A B h k) k) := by
  intro D P
  have e : Γ ⊢[PRAAx] scalarCellsEqual (evaluatedTable P k z) (matrix (cross A B h k) k k) k := by
    unfold scalarCellsEqual scalarRowEqual
    ipra_enter [hi,hj] using [P,D,subst_matrix,subst_cross,subst_pairing,
      GaussianScalarDeterminant.subst_evaluatedTable,
      RationalPolynomialDeterminantTermsGaussianEmbedding.subst_embeddedTable]
    exact value_equal_of_code ((read_basis _ _ _ _ _ _ hi hj).eqTrans
      ((read_pairing _ _ _ _ _ _ _ _ hi hj).eqTrans (matrix_lookup _ _ _ _ _ hi hj).eqSymm))
  exact (determinant_evaluation_specialization _ _ _ _ (embedded_shape _ _ _)).eqTrans
    ((scalar_det_congr _ _ _ e).eqTrans (determinant_embedding _ _).eqSymm)

private theorem norm_of_rows (F X q m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (shape : Γ ⊢[PRAAx] rowShape X m zero)
    (e : Γ ⊢[PRAAx] scalarRows X m ≐ GaussianRationalMonicReduction.constant (embed q) m) :
    Γ ⊢[PRAAx] rationalEq (norm (rows F m) X m) (power q m) := by
  have h := norm_action (rows F m) X m hm (shaped _ _) shape
  have same := actions (rows F m) m X _ hm (e.eqTrans (constant_rows q m hm).eqSymm)
  have diag := RationalSquareComposition.trans same (constant_action _ _ _ _ hm (.eqRefl _))
  exact (embed_eq_iff _ _).iffMp (h.eqTrans ((det_same diag).eqTrans
    ((diagonal_det _ _ _ (le_refl m)).eqTrans (power_embedding _ _).eqSymm)))

theorem buffer_norm (F q m d : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rationalEq (norm (rows F m) (residue F m (buffer q d) d) m) (power q m) := by
  refine norm_of_rows _ _ _ _ hm (residue_shape _ _ _ _ hm) ?_
  refine (representative _ _ _ _ hm).eqTrans
    (reduction _ _ _ _ _ hm (coefficients_length _ _) ?_)
  ipra_enter using [subst_buffer,subst_coefficients]
  exact (buffer_evaluation _ _ _).eqTrans
    ((constant_evaluation _ _ _).eqTrans (recode_eq _ (embed_canonical _))).eqSymm

theorem frame_norm (F A B h k m d : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rationalEq
      (rational F m (pad (frame A h k d) d h k) (pad (frame B h k d) d h k) h k (d+d))
      (power (determinant (cross A B h k) k) m) := by
  let D := (d+d)+(d+d)
  let X := pairing A B h k d
  let P := GaussianPolynomialDeterminant.determinant (embeddedTable X k D) k D
  let v := determinant (cross A B h k) k
  refine norm_of_rows _ _ _ _ hm (ready F m X k D hm).andE₂.andE₂ ?_
  refine (reduced F m X k D hm).eqTrans (reduction (rows F m) P v m (k*D)
    hm (determinant_length _ _ _) ?_)
  ipra_enter using [P,X,D,v,subst_pairing,subst_cross,GaussianPolynomialDeterminant.subst_determinant,
    RationalPolynomialDeterminantTermsGaussianEmbedding.subst_embeddedTable,
    RationalScalarDeterminantGaussianEmbedding.subst_determinant]
  exact (determinant_at _ _ _ _ _ _).eqTrans
    ((constant_evaluation _ _ _).eqTrans (recode_eq _ (embed_canonical _))).eqSymm

theorem frame_nonzero (F A h k m d : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] fullColumns A h k) :
    let U := pad (frame A h k d) d h k
    Γ ⊢[PRAAx] nonzero (rational F m U U h k (d+d)) :=
  (nonzero_iff_of_rationalEq (frame_norm F A A h k m d hm)).iffMpr
    (nonzero_power m (gram_nonzero rank))

#print axioms frame_at
#print axioms read_frame
#print axioms read_pairing
#print axioms determinant_at
#print axioms buffer_norm
#print axioms frame_norm
#print axioms frame_nonzero

end LeanProofs.IPRA.Analysis.RationalConstantFrame

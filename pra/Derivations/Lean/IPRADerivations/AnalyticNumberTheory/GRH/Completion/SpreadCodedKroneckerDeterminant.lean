import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianKroneckerDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDeterminantDivisor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryBlock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedLatticeGeometry
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScalarDeterminantGaussianEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowMinorGram

/-! # The ordinary block discriminant and its explicit adjugate -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedKroneckerDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (numeratorOf denominatorOf subst_denominatorOf)
open RationalNormalForm (denominator_positive)
open RationalIntegerNormalization (integerCode normalize normalize_integer)
open RationalGaussianEmbedding (embed scalarZero subst_embed embed_one embed_congr)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add positive_multiply
  positive_sum positiveTerms positive_term positive_natural positive_embed sign sign_congr
  subst_positive)
open GaussianRationalNormSquareTransport (actual_squared_norm)
open GaussianRationalHorner (qzero qadd qmul canonical canonical_congr
  subst_qzero subst_qadd subst_qmul qmul_canonical qadd_canonical)
open GaussianRationalSyntheticDivision (qone qzero_canonical qone_canonical qadd_congr qmul_congr
  qmul_zero_left qmul_zero_right qzero_add subst_qone)
open GaussianRationalMetric (qnegative subst_qnegative qnormSq qnormSq_represents)
open GaussianRationalConjugation (point point_congr point_canonical point_mul point_negative
  subst_point)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalNaturalScale (naturalPoint natural_point_zero natural_point_one
  natural_point_add natural_point_mul subst_naturalPoint)
open GaussianTranslatedNonconstant (recode_eq recode_congr recode_canonical)
open GaussianRationalL1 (rawDen raw_represents raw_den_positive)
open GaussianRationalValueEquality (valueEqual value_equal_of_code value_equal_refl
  value_equal_trans recode_equal_of_equal_values qmul_right_recode_equal)
open GaussianRationalFiniteSum (sum_succ sum_zero sum_congr_bounded multiplyBody
  multiply_body_at sum_multiply subst_sum)
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at scalarDot
  scalar_dot_congr matrixProduct product_lookup subst_scalarData subst_matrixProduct)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr
  scalar_cell_at subst_scalarDet)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianScalarRectangularDeterminant (rectangularProduct rectangular_product_lookup)
open GaussianScalarDiagonalDeterminant (diagonal diagonal_lookup)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open SourceCoefficientReductionSignedScalar (signed signed_congr signed_congr_parts
  signed_zero signed_one signed_add signed_mul signed_canonical code_numerator
  code_denominator recode_code subst_signed)
open SpreadOrthogonalProjector (adjoint gram adjoint_at subst_adjoint subst_gram)
open SpreadMatrixTrace (same read subst_same)
open SpreadNeighborDeterminantDivisor (signed_balance scalar_product_det prime_to_scalar)
open SpreadNeighborOrdinaryBlock (lt_two_cases same_of_cells gram_value gi primal block
  block00 block01 block10 block11 primal00 primal10 primal20 primal01 primal11 primal21
  subst_block subst_primal)
open TerminalRowWeightedGram (weightedAdjoint weightedGram weighted_adjoint_at
  weighted_gram_at subst_weightedAdjoint)
open TerminalRowMinorGram (crossGram exteriorWeight exteriorData exterior_gram_at minorPairTable)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

open private l02 l12 l03 l13 l23 scalarCellsEqual_of_same from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianKroneckerDeterminant

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 5: Explicit Adjugate of the Ordinary Block -/

def adjBlock : PTm n :=
  table (RationalArithmetic.select (eqb (var 0) (var 1)) (qnegative (naturalPoint one))
    (RationalArithmetic.select (var 0) (naturalPoint (num 4620)) (naturalPoint two))) two two zero

def adjPrimal : PTm n :=
  table (RationalArithmetic.select (var 1) (cell primal (var 0) one)
    (qnegative (cell primal (var 0) zero))) (succ two) two zero

ipra_subst adjBlock [subst_table, RationalArithmetic.subst_select, subst_eqb, subst_qnegative,
  subst_naturalPoint, PTm.subst_num]
ipra_subst adjPrimal [subst_table, RationalArithmetic.subst_select, subst_cell, subst_primal, subst_qnegative]

private theorem adjBlock_at (i j : PTm n) (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] cell adjBlock i j ≐
      RationalArithmetic.select (eqb i j) (qnegative (naturalPoint one))
        (RationalArithmetic.select i (naturalPoint (num 4620)) (naturalPoint two)) := by
  refine (table_lookup _ two two zero i j hi hj).eqTrans ?_
  simp only [RationalArithmetic.subst_select, subst_eqb, subst_qnegative, subst_naturalPoint,
    PTm.subst_num, Syn.subst_var, ConciseIPRA.PTm.subst_zero, one, ConciseIPRA.PTm.subst_succ,
    two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

private theorem ne01 : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := by
  refine .impI ?_
  exact lt_irrefl zero _ (lt_congr (.eqRefl zero) Prf.hyp0.eqSymm (le_refl one))

private theorem ne10 : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ zero) := by
  refine .impI ?_
  exact lt_irrefl zero _ (lt_congr (.eqRefl zero) Prf.hyp0 (le_refl one))

private theorem adjBlock00 : Γ ⊢[PRAAx] cell adjBlock zero zero ≐ naturalPoint (num 4620) :=
  (adjBlock_at zero zero l02 l02).eqTrans
    ((RationalArithmetic.select_one _ _ _ (eqb_of_eq (.eqRefl zero))).eqTrans
      (RationalArithmetic.select_zero _ _ _ (.eqRefl zero)))

private theorem adjBlock01 : Γ ⊢[PRAAx] cell adjBlock zero one ≐ qnegative (naturalPoint one) :=
  (adjBlock_at zero one l02 l12).eqTrans
    (RationalArithmetic.select_zero _ _ _ (eqb_of_ne ne01))

private theorem adjBlock10 : Γ ⊢[PRAAx] cell adjBlock one zero ≐ qnegative (naturalPoint one) :=
  (adjBlock_at one zero l12 l02).eqTrans
    (RationalArithmetic.select_zero _ _ _ (eqb_of_ne ne10))

private theorem adjBlock11 : Γ ⊢[PRAAx] cell adjBlock one one ≐ naturalPoint two :=
  (adjBlock_at one one l12 l12).eqTrans
    ((RationalArithmetic.select_one _ _ _ (eqb_of_eq (.eqRefl one))).eqTrans
      (RationalArithmetic.select_one _ _ _ (.eqRefl one)))

private theorem cellc (A : PTm n) {i j a b : PTm n} (hi : Γ ⊢[PRAAx] i ≐ a)
    (hj : Γ ⊢[PRAAx] j ≐ b) : Γ ⊢[PRAAx] cell A i j ≐ cell A a b := by
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl A, hi, hj]

private theorem integerCells_two {A : PTm n}
    (h00 : Γ ⊢[PRAAx] isIntCell (cell A zero zero))
    (h01 : Γ ⊢[PRAAx] isIntCell (cell A zero one))
    (h10 : Γ ⊢[PRAAx] isIntCell (cell A one zero))
    (h11 : Γ ⊢[PRAAx] isIntCell (cell A one one)) :
    Γ ⊢[PRAAx] integerCells A two := by
  unfold integerCells
  ipra_enter [hi] with [h00, h01, h10, h11] using [subst_integerRow, subst_cell, subst_isIntCell]
  unfold integerRow
  ipra_enter [hj] with [hi, h00, h01, h10, h11] using [subst_cell, subst_isIntCell]
  ipra_rcases lt_two_cases hi as iz | io with [hj, h00, h01, h10, h11]
  · ipra_rcases lt_two_cases hj as jz | jo with [iz, h00, h01, h10, h11]
    · exact isIntCell_congr (cellc _ iz jz).eqSymm h00
    · exact isIntCell_congr (cellc _ iz jo).eqSymm h01
  · ipra_rcases lt_two_cases hj as jz | jo with [io, h00, h01, h10, h11]
    · exact isIntCell_congr (cellc _ io jz).eqSymm h10
    · exact isIntCell_congr (cellc _ io jo).eqSymm h11

theorem integerCells_block : Γ ⊢[PRAAx] integerCells block two :=
  integerCells_two
    (isIntCell_congr block00.eqSymm (isIntCell_natural two))
    (isIntCell_congr block01.eqSymm (isIntCell_natural one))
    (isIntCell_congr block10.eqSymm (isIntCell_natural one))
    (isIntCell_congr block11.eqSymm (isIntCell_natural (num 4620)))

theorem integerCells_adjBlock : Γ ⊢[PRAAx] integerCells adjBlock two :=
  integerCells_two
    (isIntCell_congr adjBlock00.eqSymm (isIntCell_natural (num 4620)))
    (isIntCell_congr adjBlock01.eqSymm (isIntCell_qnegative (isIntCell_natural one)))
    (isIntCell_congr adjBlock10.eqSymm (isIntCell_qnegative (isIntCell_natural one)))
    (isIntCell_congr adjBlock11.eqSymm (isIntCell_natural two))

private theorem prod_cell2 (A B a b : PTm n) (ha : Γ ⊢[PRAAx] lt a two) (hb : Γ ⊢[PRAAx] lt b two) :
    Γ ⊢[PRAAx] cell (matrixProduct A B two) a b ≐
      qadd (qadd qzero (qmul (cell A a zero) (cell B zero b))) (qmul (cell A a one) (cell B one b)) := by
  refine (product_lookup A B two a b ha hb).eqTrans ?_
  have e0 : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody one (scalarData A B a b) ≐
      qadd qzero (qmul (cell A a zero) (cell B zero b)) :=
    (GaussianRationalFiniteSum.sum_succ scalarBody zero (scalarData A B a b)).eqTrans
      (qadd_congr (GaussianRationalFiniteSum.sum_zero scalarBody _) (scalar_body_at A B a b zero))
  exact (GaussianRationalFiniteSum.sum_succ scalarBody one (scalarData A B a b)).eqTrans
    (qadd_congr e0 (scalar_body_at A B a b one))

theorem block_mul_adjBlock :
    Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct block adjBlock two)
      (diagonal (naturalPoint (num 9239)) two two) two := by
  let P := matrixProduct (block : PTm n) adjBlock two
  let D := diagonal (naturalPoint (num 9239) : PTm n) two two
  have h00 : Γ ⊢[PRAAx] cell P zero zero ≐ cell D zero zero := by
    have hL : Γ ⊢[PRAAx] _ := (prod_cell2 block adjBlock zero zero l02 l02).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr block00 adjBlock00)) (qmul_congr block01 adjBlock10))
    have hR : Γ ⊢[PRAAx] _ := (diagonal_lookup (naturalPoint (num 9239)) two two zero zero l02 l02).eqTrans
      (qmul_congr (delta_equal zero zero (.eqRefl zero)) (GaussianScalarDiagonalDeterminant.weight_upper _ two zero l02))
    exact hL.eqTrans ((by unfold naturalPoint; ipra_gauss_eq :
      Γ ⊢[PRAAx] _ ≐ _).eqTrans hR.eqSymm)
  have h01 : Γ ⊢[PRAAx] cell P zero one ≐ cell D zero one := by
    have hL : Γ ⊢[PRAAx] _ := (prod_cell2 block adjBlock zero one l02 l12).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr block00 adjBlock01)) (qmul_congr block01 adjBlock11))
    have hR : Γ ⊢[PRAAx] _ := (diagonal_lookup (naturalPoint (num 9239)) two two zero one l02 l12).eqTrans
      (qmul_congr (delta_unequal zero one ne01) (GaussianScalarDiagonalDeterminant.weight_upper _ two zero l02))
    exact hL.eqTrans ((by unfold naturalPoint; ipra_gauss_eq :
      Γ ⊢[PRAAx] _ ≐ _).eqTrans hR.eqSymm)
  have h10 : Γ ⊢[PRAAx] cell P one zero ≐ cell D one zero := by
    have hL : Γ ⊢[PRAAx] _ := (prod_cell2 block adjBlock one zero l12 l02).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr block10 adjBlock00)) (qmul_congr block11 adjBlock10))
    have hR : Γ ⊢[PRAAx] _ := (diagonal_lookup (naturalPoint (num 9239)) two two one zero l12 l02).eqTrans
      (qmul_congr (delta_unequal one zero ne10) (GaussianScalarDiagonalDeterminant.weight_upper _ two one l12))
    exact hL.eqTrans ((by unfold naturalPoint; ipra_gauss_eq :
      Γ ⊢[PRAAx] _ ≐ _).eqTrans hR.eqSymm)
  have h11 : Γ ⊢[PRAAx] cell P one one ≐ cell D one one := by
    have hL : Γ ⊢[PRAAx] _ := (prod_cell2 block adjBlock one one l12 l12).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr block10 adjBlock01)) (qmul_congr block11 adjBlock11))
    have hR : Γ ⊢[PRAAx] _ := (diagonal_lookup (naturalPoint (num 9239)) two two one one l12 l12).eqTrans
      (qmul_congr (delta_equal one one (.eqRefl one)) (GaussianScalarDiagonalDeterminant.weight_upper _ two one l12))
    exact hL.eqTrans ((by unfold naturalPoint; ipra_gauss_eq :
      Γ ⊢[PRAAx] _ ≐ _).eqTrans hR.eqSymm)
  exact scalarCellsEqual_of_same (same_of_cells h00 h01 h10 h11)

private theorem qnegative_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] qnegative a ≐ qnegative b := by
  ipra_congr (qnegative (var 0) : PTm 1) with [h] using [subst_qnegative]

private theorem adjPrimal_col0 (r : PTm n) (hr : Γ ⊢[PRAAx] lt r (succ two)) :
    Γ ⊢[PRAAx] cell adjPrimal r zero ≐ cell primal r one :=
  (table_lookup _ (succ two) two zero r zero hr l02).eqTrans (by
    simp only [RationalArithmetic.subst_select, subst_cell, subst_primal, subst_qnegative,
      Syn.subst_var, ConciseIPRA.PTm.subst_zero, one, ConciseIPRA.PTm.subst_succ,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact RationalArithmetic.select_zero _ _ _ (.eqRefl zero))

private theorem adjPrimal_col1 (r : PTm n) (hr : Γ ⊢[PRAAx] lt r (succ two)) :
    Γ ⊢[PRAAx] cell adjPrimal r one ≐ qnegative (cell primal r zero) :=
  (table_lookup _ (succ two) two zero r one hr l12).eqTrans (by
    simp only [RationalArithmetic.subst_select, subst_cell, subst_primal, subst_qnegative,
      Syn.subst_var, ConciseIPRA.PTm.subst_zero, one, ConciseIPRA.PTm.subst_succ,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact RationalArithmetic.select_one _ _ _ (.eqRefl one))

private theorem adjPrimal00 : Γ ⊢[PRAAx] cell (adjPrimal : PTm n) zero zero ≐ gi one (num 9) :=
  (adjPrimal_col0 zero l03).eqTrans primal01
private theorem adjPrimal10 : Γ ⊢[PRAAx] cell (adjPrimal : PTm n) one zero ≐ gi (num 9) zero :=
  (adjPrimal_col0 one l13).eqTrans primal11
private theorem adjPrimal20 : Γ ⊢[PRAAx] cell (adjPrimal : PTm n) two zero ≐ gi (num 64) (num 19) :=
  (adjPrimal_col0 two l23).eqTrans primal21
private theorem adjPrimal01 : Γ ⊢[PRAAx] cell (adjPrimal : PTm n) zero one ≐ qnegative (gi one zero) :=
  (adjPrimal_col1 zero l03).eqTrans (qnegative_congr primal00)
private theorem adjPrimal11 : Γ ⊢[PRAAx] cell (adjPrimal : PTm n) one one ≐ qnegative (gi zero one) :=
  (adjPrimal_col1 one l13).eqTrans (qnegative_congr primal10)
private theorem adjPrimal21 : Γ ⊢[PRAAx] cell (adjPrimal : PTm n) two one ≐ qnegative (gi zero zero) :=
  (adjPrimal_col1 two l23).eqTrans (qnegative_congr primal20)

private theorem adjGram00 :
    Γ ⊢[PRAAx] cell (gram (adjPrimal : PTm n) (succ two) two) zero zero ≐ naturalPoint (num 4620) :=
  gram_value l02 l02 adjPrimal00 adjPrimal10 adjPrimal20 adjPrimal00 adjPrimal10 adjPrimal20
    (by unfold gi naturalPoint; ipra_gauss_eq)

private theorem adjGram01 :
    Γ ⊢[PRAAx] cell (gram (adjPrimal : PTm n) (succ two) two) zero one ≐ qnegative (naturalPoint one) :=
  gram_value l02 l12 adjPrimal00 adjPrimal10 adjPrimal20 adjPrimal01 adjPrimal11 adjPrimal21
    (by unfold gi naturalPoint; ipra_gauss_eq)

private theorem adjGram10 :
    Γ ⊢[PRAAx] cell (gram (adjPrimal : PTm n) (succ two) two) one zero ≐ qnegative (naturalPoint one) :=
  gram_value l12 l02 adjPrimal01 adjPrimal11 adjPrimal21 adjPrimal00 adjPrimal10 adjPrimal20
    (by unfold gi naturalPoint; ipra_gauss_eq)

private theorem adjGram11 :
    Γ ⊢[PRAAx] cell (gram (adjPrimal : PTm n) (succ two) two) one one ≐ naturalPoint two :=
  gram_value l12 l12 adjPrimal01 adjPrimal11 adjPrimal21 adjPrimal01 adjPrimal11 adjPrimal21
    (by unfold gi naturalPoint; ipra_gauss_eq)

theorem adjBlock_gram :
    Γ ⊢[PRAAx] scalarCellsEqual adjBlock (gram adjPrimal (succ two) two) two :=
  scalarCellsEqual_of_same
    (same_of_cells (adjBlock00.eqTrans adjGram00.eqSymm) (adjBlock01.eqTrans adjGram01.eqSymm)
      (adjBlock10.eqTrans adjGram10.eqSymm) (adjBlock11.eqTrans adjGram11.eqSymm))

/-! ## Section 6: Master Block-Kronecker Discriminant Coprimality -/

theorem block_kron_discriminant_coprime {K C G M_cyc b m q p : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hK : Γ ⊢[PRAAx] isKron K block C two two m m)
    (hC : Γ ⊢[PRAAx] integerCells C m)
    (hG : Γ ⊢[PRAAx] integerCells G m)
    (hGram : Γ ⊢[PRAAx] scalarCellsEqual G (gram M_cyc b m) m)
    (hProd : Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct C G m) (diagonal (naturalPoint q) m m) m)
    (hCop : Γ ⊢[PRAAx] neg (rem (num 9239 * q) p ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem (detDisc K (two * m)) p ≐ zero) := by
  let B_kron := kron adjBlock G two two m m
  have hBkron : Γ ⊢[PRAAx] _ := kron_isKron adjBlock G two two m m
  have hIntK := integerCells_of_isKron hK integerCells_block hC
  have hIntB := integerCells_of_isKron hBkron integerCells_adjBlock hG
  have hProdKron := matrixProduct_kron_diagonal hK hBkron block_mul_adjBlock hProd
  let P_gram := gram (kron adjPrimal M_cyc (succ two) two b m) (succ two * b) (two * m)
  have hPgramKron := gram_kron (kron_isKron (Γ := Γ) adjPrimal M_cyc (succ two) two b m)
  have hBPeq : Γ ⊢[PRAAx] scalarCellsEqual B_kron P_gram (two * m) :=
    scalarCellsEqual_of_isKron hBkron hPgramKron adjBlock_gram hGram
  have hOne3b : Γ ⊢[PRAAx] le one (succ two * b) := Common.one_le_mul _ _ (by ipra_le!) hb
  have hPosP : Γ ⊢[PRAAx] positive (scalarDet P_gram (two * m)) :=
    positive_scalarDet_gram (kron adjPrimal M_cyc (succ two) two b m) (succ two * b) (two * m) hOne3b
  have hPosB : Γ ⊢[PRAAx] positive (scalarDet B_kron (two * m)) :=
    positive_congr (scalar_det_congr B_kron P_gram (two * m) hBPeq).eqSymm hPosP
  exact prime_to_detDisc hp hIntK hIntB hPosB hProdKron hCop

#print axioms block_mul_adjBlock
#print axioms adjBlock_gram
#print axioms block_kron_discriminant_coprime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedKroneckerDeterminant

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDeterminantDivisor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryBlock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedLatticeGeometry
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScalarDeterminantGaussianEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowMinorGram

/-!
# Coded Kronecker Determinants and Ordinary Block Discriminant

Establishes the discriminant coprimality theorem for coded Kronecker tables `block ⊗ C`:
1. Entrywise integer cells `integerCells A m`, closure under `matrixProduct`, and integer
   representation `scalarDet A m ≐ signed (detPos A m) (detNeg A m)` (`scalarDet_integer`).
2. Positivity of coded Gram determinants `positive (scalarDet (gram A b N) N)` via
   Cauchy–Binet exterior minors (`positive_scalarDet_gram`).
3. Positivity transfer and prime-divisor exclusion `neg (rem (detDisc R m) p ≐ zero)` from
   an integral right partner with positive Gram determinant (`positive_det_of_product_pos`,
   `prime_to_detDisc`).
4. Representation-independent Kronecker product laws for `matrixProduct`, diagonal scalar
   inverses, and `gram` (`matrixProduct_of_isKron`, `matrixProduct_kron_diagonal`, `gram_kron`).
5. Explicit $2 \times 2$ adjugate `adjBlock` of `SpreadNeighborOrdinaryBlock.block` with
   `block · adjBlock = 9239 I₂` and `adjBlock = gram adjPrimal 3 2` (`block_mul_adjBlock`,
   `adjBlock_gram`).
6. Master discriminant coprimality theorem `block_kron_discriminant_coprime` for `block ⊗ C`.
-/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Basic Helpers -/

private theorem qmul_one_left (q : PTm n) (hq : Γ ⊢[PRAAx] canonical q) :
    Γ ⊢[PRAAx] qmul qone q ≐ q :=
  (qmul_commutative _ _).eqTrans (qmul_one_right q hq)

private theorem norm_positive (q : PTm n) : Γ ⊢[PRAAx] positive (qmul q (point q)) := by
  have hd := raw_den_positive (Γ := Γ) q
  exact positive_congr (actual_squared_norm q).eqSymm
    (positive_embed _
      (GaussianRationalL1.nonnegative_of_representation _ _ _ (Common.one_le_mul _ _ hd hd)
        (qnormSq_represents _ _ _ hd (raw_represents _))))

private theorem natural_signed (a : PTm n) : Γ ⊢[PRAAx] naturalPoint a ≐ signed a zero := by
  ipra_induct a using [subst_naturalPoint, subst_signed]
  · exact natural_point_zero.eqTrans signed_zero.eqSymm
  · ipra_step [ih] using [subst_naturalPoint, subst_signed]
    ipra_rw [succ_eq_add_one (var 0 : PTm (n + 1))] using [subst_signed, subst_naturalPoint]
    exact (natural_point_add (var 0) one).eqSymm.eqTrans
      ((qadd_congr ih (natural_point_one.eqTrans signed_one.eqSymm)).eqTrans
        ((signed_add _ _ _ _).eqTrans (signed_congr (by ipra_ring))))

private theorem qmul_middle_swap (a b c d : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul a b) (qmul c d) ≐ qmul (qmul a c) (qmul b d) := by
  have h1 : Γ ⊢[PRAAx] qmul b (qmul c d) ≐ qmul c (qmul b d) :=
    (qmul_associative b c d).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative b c) (.eqRefl d)).eqTrans (qmul_associative c b d))
  exact (qmul_associative a b (qmul c d)).eqTrans
    ((qmul_congr (.eqRefl a) h1).eqTrans (qmul_associative a c (qmul b d)).eqSymm)

private theorem qmul_valueEqual {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] valueEqual a a') (hb : Γ ⊢[PRAAx] valueEqual b b') :
    Γ ⊢[PRAAx] qmul a b ≐ qmul a' b' := by
  have h1 : Γ ⊢[PRAAx] qmul a b ≐ qmul a b' :=
    qmul_right_recode_equal a b b' (recode_equal_of_equal_values b b' hb)
  have h2 : Γ ⊢[PRAAx] qmul b' a ≐ qmul b' a' :=
    qmul_right_recode_equal b' a a' (recode_equal_of_equal_values a a' ha)
  exact h1.eqTrans ((qmul_commutative a b').eqTrans (h2.eqTrans (qmul_commutative b' a')))

theorem scalarCellsEqual_refl (A : PTm n) (m : PTm n) :
    Γ ⊢[PRAAx] scalarCellsEqual A A m := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi, hj]
  exact value_equal_refl _

/-! ## Section 1: Entrywise Integer Cells and Integer Determinants -/

def isIntCell (q : PTm n) : Fm PTm n :=
  (denominatorOf (fstT q) ≐ one) ⋏ (q ≐ embed (fstT q))

def integerRow (A m i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ isIntCell (cell (Syn.shift A) (Syn.shift i) (var 0)))

def integerCells (A m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ integerRow (Syn.shift A) (Syn.shift m) (var 0))

ipra_subst isIntCell [subst_denominatorOf, subst_fstT, one, subst_embed]
ipra_subst integerRow [Syn.subst_shift, Syn.shift_subst, subst_isIntCell, subst_cell]
ipra_subst integerCells [Syn.subst_shift, Syn.shift_subst, subst_integerRow]

theorem integerCells_at {A m i j : PTm n} (h : Γ ⊢[PRAAx] integerCells A m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] isIntCell (cell A i j) := by
  have row : Γ ⊢[PRAAx] integerRow A m i := by
    ipra_elim h at i with [hi] using [integerCells]
  ipra_elim row at j with [hj] using [integerRow]

theorem isIntCell_congr {q r : PTm n} (h : Γ ⊢[PRAAx] q ≐ r) (hq : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] isIntCell r := by
  have e := Prf.eqSubst (isIntCell (var 0) : Fm PTm 1) ![q] ![r]
    (fun i => by fin_cases i; exact h) (by simpa [subst_isIntCell] using hq)
  simpa [subst_isIntCell] using e

private theorem denominatorOf_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] denominatorOf a ≐ denominatorOf b := by
  ipra_congr (denominatorOf (var 0) : PTm 1) with [h] using [subst_denominatorOf]

private theorem recode_den_one {d : PTm n} (hd : Γ ⊢[PRAAx] denominatorOf d ≐ one) :
    Γ ⊢[PRAAx] RationalArithmetic.recode d ≐ integerCode (numeratorOf d) := by
  let a := numeratorOf d
  have hNorm1 : Γ ⊢[PRAAx] RationalArithmetic.recode d ≐ normalize a one := by
    unfold RationalArithmetic.recode
    ipra_congr (normalize (⟨var 0, var 1⟩ : ZT 3) (var 2) : PTm 3)
      with [.eqRefl a.pos, .eqRefl a.neg, hd]
      using [RationalIntegerNormalization.subst_normalize, ZT.subst]
  have hNorm2 : Γ ⊢[PRAAx] normalize a one ≐ integerCode a :=
    normalize_integer a a one (le_refl one) (ZT.derive (by
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one]
      ring))
  exact hNorm1.eqTrans hNorm2

private theorem embed_signed_of_den_one {d : PTm n} (hd : Γ ⊢[PRAAx] denominatorOf d ≐ one) :
    Γ ⊢[PRAAx] embed d ≐ signed (numeratorOf d).pos (numeratorOf d).neg := by
  let a := numeratorOf d
  have hRec : Γ ⊢[PRAAx] RationalArithmetic.recode d ≐ RationalArithmetic.recode (integerCode a) :=
    (recode_den_one hd).eqTrans (recode_code a).eqSymm
  exact congrPairT hRec (.eqRefl scalarZero)

theorem isIntCell_signed (a b : PTm n) : Γ ⊢[PRAAx] isIntCell (signed a b) := by
  let z : ZT n := ⟨a, b⟩
  have hFst : Γ ⊢[PRAAx] fstT (signed a b) ≐ integerCode z :=
    (fst_pair _ _).eqTrans (recode_code z)
  have hDen : Γ ⊢[PRAAx] denominatorOf (fstT (signed a b)) ≐ one :=
    (denominatorOf_congr hFst).eqTrans (code_denominator z)
  have hEmb : Γ ⊢[PRAAx] embed (fstT (signed a b)) ≐ signed a b := embed_congr hFst
  exact .andI hDen hEmb.eqSymm

theorem eq_signed_of_isIntCell {q : PTm n} (hq : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] q ≐ signed (numeratorOf (fstT q)).pos (numeratorOf (fstT q)).neg :=
  hq.andE₂.eqTrans (embed_signed_of_den_one hq.andE₁)

theorem isIntCell_natural (a : PTm n) : Γ ⊢[PRAAx] isIntCell (naturalPoint a) :=
  isIntCell_congr (natural_signed a).eqSymm (isIntCell_signed a zero)

theorem isIntCell_qzero : Γ ⊢[PRAAx] isIntCell (qzero : PTm n) :=
  isIntCell_congr signed_zero (isIntCell_signed zero zero)

theorem isIntCell_qone : Γ ⊢[PRAAx] isIntCell (qone : PTm n) :=
  isIntCell_congr signed_one (isIntCell_signed one zero)

theorem isIntCell_qnegative {q : PTm n} (hq : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] isIntCell (qnegative q) := by
  have hqS := eq_signed_of_isIntCell hq
  have hNeg : Γ ⊢[PRAAx] qnegative q ≐
      signed (numeratorOf (fstT q)).neg (numeratorOf (fstT q)).pos := by
    have hc : Γ ⊢[PRAAx] qnegative q ≐ qnegative (signed (numeratorOf (fstT q)).pos (numeratorOf (fstT q)).neg) := by
      ipra_congr (qnegative (var 0) : PTm 1) with [hqS] using [subst_qnegative]
    exact hc.eqTrans (SourceCoefficientReductionSignedScalar.signed_neg _ _)
  exact isIntCell_congr hNeg.eqSymm (isIntCell_signed _ _)

theorem isIntCell_qadd {q r : PTm n} (hq : Γ ⊢[PRAAx] isIntCell q)
    (hr : Γ ⊢[PRAAx] isIntCell r) : Γ ⊢[PRAAx] isIntCell (qadd q r) :=
  isIntCell_congr
    ((qadd_congr (eq_signed_of_isIntCell hq) (eq_signed_of_isIntCell hr)).eqTrans
      (signed_add _ _ _ _)).eqSymm
    (isIntCell_signed _ _)

theorem isIntCell_qmul {q r : PTm n} (hq : Γ ⊢[PRAAx] isIntCell q)
    (hr : Γ ⊢[PRAAx] isIntCell r) : Γ ⊢[PRAAx] isIntCell (qmul q r) :=
  isIntCell_congr
    ((qmul_congr (eq_signed_of_isIntCell hq) (eq_signed_of_isIntCell hr)).eqTrans
      (signed_mul _ _ _ _)).eqSymm
    (isIntCell_signed _ _)

private theorem isIntCell_sum (f : PTm 2) (m x : PTm n)
    (hf : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ isIntCell (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] isIntCell (GaussianRationalFiniteSum.sum f m x) := by
  ipra_binduct_upto m using [subst_isIntCell, subst_sum]
  · exact isIntCell_congr (GaussianRationalFiniteSum.sum_zero f x).eqSymm isIntCell_qzero
  · ipra_step [ih, hlt] using [subst_isIntCell, subst_sum]
    exact isIntCell_congr (GaussianRationalFiniteSum.sum_succ f (var 0) (Syn.shift x)).eqSymm
      (isIntCell_qadd ih (.impE hf.allOpen.wk.wk hlt))

theorem integerCells_matrixProduct {A B m : PTm n}
    (hA : Γ ⊢[PRAAx] integerCells A m) (hB : Γ ⊢[PRAAx] integerCells B m) :
    Γ ⊢[PRAAx] integerCells (matrixProduct A B m) m := by
  unfold integerCells integerRow
  ipra_enter [hi, hj] with [hA, hB] using [subst_isIntCell, subst_cell, subst_matrixProduct]
  refine isIntCell_congr (product_lookup _ _ _ _ _ hi hj).eqSymm ?_
  refine isIntCell_sum scalarBody _ _ ?_
  ipra_enter [hk] with [hi, hj, hA, hB] using [subst_isIntCell, subst_scalarData, subst_inst2]
  refine isIntCell_congr (scalar_body_at _ _ _ _ (var 0)).eqSymm ?_
  exact isIntCell_qmul (integerCells_at hA hi hk) (integerCells_at hB hk hj)

def detPos (A m : PTm n) : PTm n := (numeratorOf (fstT (scalarDet A m))).pos
def detNeg (A m : PTm n) : PTm n := (numeratorOf (fstT (scalarDet A m))).neg
def detDisc (A m : PTm n) : PTm n := monus (detPos A m) (detNeg A m)

ipra_subst detPos [numeratorOf, ZT.subst, subst_fstT, subst_scalarDet]
ipra_subst detNeg [numeratorOf, ZT.subst, subst_fstT, subst_scalarDet]
ipra_subst detDisc [detPos, detNeg]

private def reTable (A m : PTm n) : PTm n :=
  table (fstT (cell (var 2) (var 0) (var 1))) m m A

ipra_subst reTable [subst_table]

private theorem reTable_at (A m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (reTable A m) i j ≐ fstT (cell A i j) := by
  refine (table_lookup _ m m A i j hi hj).eqTrans ?_
  simp only [subst_fstT, subst_cell, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact .eqRefl _

private theorem integerCells_det_cell {A m : PTm n} (h : Γ ⊢[PRAAx] integerCells A m) :
    Γ ⊢[PRAAx] isIntCell (scalarDet A m) := by
  let R := reTable A m
  have hIntMat : Γ ⊢[PRAAx] RationalDeterminantPrimeIntegral.integerMatrix R m := by
    unfold RationalDeterminantPrimeIntegral.integerMatrix RationalDeterminantPrimeIntegral.integerRow
    ipra_enter [hi, hj] with [h] using [R, subst_denominatorOf, subst_cell, subst_reTable]
    have hc := integerCells_at h hi hj
    have hr := reTable_at (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift m)) (var 1) (var 0) hi hj
    exact (denominatorOf_congr hr).eqTrans hc.andE₁
  have hDenD := RationalDeterminantPrimeIntegral.determinant_denominator_one R m hIntMat
  let d := RationalScalarDeterminantGaussianEmbedding.determinant R m
  have hEmbSigned : Γ ⊢[PRAAx] embed d ≐ signed (numeratorOf d).pos (numeratorOf d).neg :=
    embed_signed_of_den_one hDenD
  have hEqMat : Γ ⊢[PRAAx] scalarCellsEqual A (RationalRowSpanGaussianEmbedding.matrix R m m) m := by
    unfold scalarCellsEqual scalarRowEqual
    ipra_enter [hi, hj] with [h] using [R, subst_cell, RationalRowSpanGaussianEmbedding.subst_matrix, subst_reTable]
    have hc := integerCells_at h hi hj
    have hLook := RationalRowSpanGaussianEmbedding.matrix_lookup
      (reTable (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift m)))
      (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m)) (var 1) (var 0) hi hj
    have hr := reTable_at (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift m)) (var 1) (var 0) hi hj
    exact value_equal_of_code (hc.andE₂.eqTrans (hLook.eqTrans (embed_congr hr)).eqSymm)
  have hDetEq : Γ ⊢[PRAAx] scalarDet A m ≐ embed d :=
    (scalar_det_congr _ _ m hEqMat).eqTrans
      (RationalScalarDeterminantGaussianEmbedding.determinant_embedding R m).eqSymm
  exact isIntCell_congr (hDetEq.eqTrans hEmbSigned).eqSymm (isIntCell_signed _ _)

theorem scalarDet_integer {A m : PTm n} (h : Γ ⊢[PRAAx] integerCells A m) :
    Γ ⊢[PRAAx] scalarDet A m ≐ signed (detPos A m) (detNeg A m) :=
  eq_signed_of_isIntCell (integerCells_det_cell h)

theorem scalarDet_nonneg_signed {A m : PTm n} (h : Γ ⊢[PRAAx] integerCells A m)
    (hp : Γ ⊢[PRAAx] positive (scalarDet A m)) :
    Γ ⊢[PRAAx] scalarDet A m ≐ signed (detDisc A m) zero :=
  (scalarDet_integer h).eqTrans
    (signed_congr ((add_zero _).eqTrans ((eq_add_of_le hp.andE₂).eqTrans (add_comm _ _))))

/-! ## Section 2: Positivity of Coded Gram Determinants via Cauchy–Binet -/

private theorem l02 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
private theorem l12 : Γ ⊢[PRAAx] lt (one : PTm n) two := by ipra_le!
private theorem l03 : Γ ⊢[PRAAx] lt (zero : PTm n) (succ two) := by ipra_le!
private theorem l13 : Γ ⊢[PRAAx] lt (one : PTm n) (succ two) := by ipra_le!
private theorem l23 : Γ ⊢[PRAAx] lt (two : PTm n) (succ two) := by ipra_le!

private theorem positive_weighted_gram_diag (w : PTm 2) (A b M x i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] positive (cell (weightedGram w A b M x) i i) := by
  have hCell : Γ ⊢[PRAAx] cell (weightedGram w A b M x) i i ≐
      GaussianRationalFiniteSum.sum scalarBody b (scalarData (weightedAdjoint w A b M x) A i i) := by
    unfold weightedGram
    exact right_map_cell (weightedAdjoint w A b M x) A M b M i i hi hi
  refine positive_congr hCell.eqSymm (positive_sum scalarBody b _ ?_)
  unfold positiveTerms
  ipra_enter [hr] with [hi] using [subst_positive, subst_inst2, subst_scalarData, subst_weightedAdjoint]
  let q := cell (Syn.shift A) (var 0) (Syn.shift i)
  let c := naturalPoint (inst2 w (var 0) (Syn.shift x))
  have ha := weighted_adjoint_at w (Syn.shift A) (Syn.shift b) (Syn.shift M) (Syn.shift x) hi hr
  exact positive_congr
    ((scalar_body_at (weightedAdjoint w (Syn.shift A) (Syn.shift b) (Syn.shift M) (Syn.shift x))
        (Syn.shift A) (Syn.shift i) (Syn.shift i) (var 0)).eqTrans
      ((qmul_congr ha (.eqRefl q)).eqTrans
        ((qmul_associative c (point q) q).eqTrans
          (qmul_congr (.eqRefl c) (qmul_commutative (point q) q))))).eqSymm
    (positive_multiply _ _ (positive_natural _) (norm_positive q))

theorem positive_scalarDet_gram (A b N : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] positive (scalarDet (gram A b N) N) := by
  let w1 : PTm 2 := one
  let A0 := RationalArithmetic.select (zero : PTm n) A A
  let W := crossGram w1 A A b N zero
  let W0 := crossGram w1 A0 A0 b N zero
  have hSel : Γ ⊢[PRAAx] A0 ≐ A := RationalArithmetic.select_zero zero A A (.eqRefl zero)
  have hCrossEq : Γ ⊢[PRAAx] W ≐ W0 := by
    unfold W W0 crossGram
    ipra_congr (rectangularProduct (weightedAdjoint w1 (var 0) (var 1) (var 2) zero)
        (var 0) (var 1) (var 2) : PTm 3)
      with [hSel.eqSymm, .eqRefl b, .eqRefl N]
      using [GaussianScalarRectangularDeterminant.subst_rectangularProduct, subst_weightedAdjoint]
  have hGramEqCross : Γ ⊢[PRAAx] scalarCellsEqual (gram A b N) W N := by
    unfold scalarCellsEqual scalarRowEqual
    ipra_enter [hi, hj] using [W, crossGram, subst_cell, subst_gram,
      GaussianScalarRectangularDeterminant.subst_rectangularProduct, subst_weightedAdjoint]
    have hG := right_map_cell
      (weightedAdjoint w1 (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift b)) (Syn.shift (Syn.shift N)) zero)
      (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift b)) (Syn.shift (Syn.shift N))
      (var 1) (var 0) hi hj
    have hC := rectangular_product_lookup
      (weightedAdjoint w1 (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift b)) (Syn.shift (Syn.shift N)) zero)
      (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift b)) (Syn.shift (Syn.shift N))
      (var 1) (var 0) hi hj
    exact value_equal_of_code (hG.eqTrans hC.eqSymm)
  have hDetEq : Γ ⊢[PRAAx] scalarDet (gram A b N) N ≐ scalarDet W N :=
    scalar_det_congr _ _ N hGramEqCross
  have hDetW : Γ ⊢[PRAAx] scalarDet W N ≐ scalarDet W0 N := by
    ipra_congr (scalarDet (var 0) (var 1) : PTm 2) with [hCrossEq, .eqRefl N] using [subst_scalarDet]
  have hExt : Γ ⊢[PRAAx] cell (weightedGram (exteriorWeight w1) (minorPairTable A A b N)
      (pw b N) two (exteriorData b N zero)) zero zero ≐ scalarDet W0 N :=
    exterior_gram_at w1 A A b N zero zero zero hb l02 l02
  exact positive_congr (hExt.eqTrans (hDetEq.eqTrans hDetW).eqSymm)
    (positive_weighted_gram_diag (Γ := Γ) (exteriorWeight w1) (minorPairTable A A b N)
      (pw b N) two (exteriorData b N zero) zero (l02 (Γ := Γ)))

/-! ## Section 3: Positivity Transfer and Prime-Divisor Exclusion -/

private theorem succ_pred_of_lt {x y : PTm n} (h : Γ ⊢[PRAAx] lt x y) :
    Γ ⊢[PRAAx] y ≐ succ (pred y) := by
  refine .orE (zero_or_succ y) ?_ Prf.hyp0
  have h0 : (y ≐ zero) :: Γ ⊢[PRAAx] lt x zero :=
    lt_congr (.eqRefl _) Prf.hyp0 h.wk
  exact .botE _ (lt_irrefl _ _ (lt_of_le_of_lt (zero_le _) h0))

private theorem one_le_pw {N : PTm n} (hN : Γ ⊢[PRAAx] le one N) (m : PTm n) :
    Γ ⊢[PRAAx] le one (pw N m) := by
  ipra_induct m using [subst_ap2]
  · exact le_congr (.eqRefl one) (pw_zero N).eqSymm (le_refl one)
  · ipra_step [ih] with [hN] using [subst_ap2]
    exact le_congr (.eqRefl one) (pw_succ (Syn.shift N) (var 0)).eqSymm
      (Common.one_le_mul _ _ ih hN)

private theorem one_le_of_rem_nz {N p : PTm n} (h : Γ ⊢[PRAAx] neg (rem N p ≐ zero)) :
    Γ ⊢[PRAAx] le one N := by
  refine .orE (zero_or_succ N) ?_ ?_
  · have hRem : (N ≐ zero) :: Γ ⊢[PRAAx] rem N p ≐ zero := by
      have hC : (N ≐ zero) :: Γ ⊢[PRAAx] rem N p ≐ rem zero p := by
        ipra_congr (rem (var 0) (var 1) : PTm 2) with [Prf.hyp0, .eqRefl p] using [subst_ap2]
      exact hC.eqTrans (rem_zero p)
    exact .botE _ (.impE h.wk hRem)
  · exact le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _)

theorem positive_det_of_product_pos {R B m N : PTm n}
    (hR : Γ ⊢[PRAAx] integerCells R m) (hB : Γ ⊢[PRAAx] integerCells B m)
    (hProd : Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct R B m) (diagonal (naturalPoint N) m m) m)
    (hN : Γ ⊢[PRAAx] le one N) (hPosB : Γ ⊢[PRAAx] positive (scalarDet B m)) :
    Γ ⊢[PRAAx] positive (scalarDet R m) := by
  let aPos := detPos R m
  let aNeg := detNeg R m
  let dB := detDisc B m
  have hdR := scalarDet_integer hR
  have hdB := scalarDet_nonneg_signed hB hPosB
  have hDetProd := (scalar_product_det hProd).eqSymm.eqTrans
    ((scalar_det_multiply R B m).eqTrans (qmul_congr hdR hdB))
  have hMulSigned : Γ ⊢[PRAAx] signed (pw N m) zero ≐
      signed (aPos * dB + aNeg * zero) (aPos * zero + aNeg * dB) :=
    hDetProd.eqTrans (signed_mul aPos aNeg dB zero)
  have hBal : Γ ⊢[PRAAx] pw N m + (aPos * zero + aNeg * dB) ≐
      (aPos * dB + aNeg * zero) + zero := signed_balance hMulSigned
  have hEqNat : Γ ⊢[PRAAx] pw N m + aNeg * dB ≐ aPos * dB :=
    (by ipra_ring : Γ ⊢[PRAAx] pw N m + aNeg * dB ≐ pw N m + (aPos * zero + aNeg * dB)).eqTrans
      (hBal.eqTrans (by ipra_ring))
  refine .orE (le_total aPos aNeg) ?_ ?_
  · let Δ := le aPos aNeg :: Γ
    have hLeMul : Δ ⊢[PRAAx] le (aPos * dB) (aNeg * dB) :=
      mul_le_mul_right dB (Prf.hyp0 : Δ ⊢[PRAAx] le aPos aNeg)
    have hLeSum : Δ ⊢[PRAAx] le (pw N m + aNeg * dB) (aNeg * dB) :=
      le_congr hEqNat.wk.eqSymm (.eqRefl _) hLeMul
    let remPw := monus (pw N m) one
    have hPw : Δ ⊢[PRAAx] pw N m ≐ one + remPw := eq_add_of_le (one_le_pw hN m).wk
    have hEqLt : Δ ⊢[PRAAx] pw N m + aNeg * dB ≐ succ (aNeg * dB) + remPw :=
      (congrAdd hPw (.eqRefl _)).eqTrans
        ((by ipra_ring : Δ ⊢[PRAAx] (one + remPw) + aNeg * dB ≐ (aNeg * dB + one) + remPw).eqTrans
          (congrAdd (succ_eq_add_one _).eqSymm (.eqRefl _)))
    have hLtSum : Δ ⊢[PRAAx] lt (aNeg * dB) (pw N m + aNeg * dB) := le_of_eq_add hEqLt
    exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hLtSum hLeSum))
  · let Δ := le aNeg aPos :: Γ
    let d := monus aPos aNeg
    have hDiff : Δ ⊢[PRAAx] aPos + zero ≐ d + aNeg :=
      (add_zero _).eqTrans ((eq_add_of_le Prf.hyp0).eqTrans (add_comm _ _))
    have hNat : Δ ⊢[PRAAx] signed aPos aNeg ≐ naturalPoint d :=
      (signed_congr hDiff).eqTrans (natural_signed d).eqSymm
    exact positive_congr (hdR.wk.eqTrans hNat).eqSymm (positive_natural d)

theorem prime_to_detDisc {R B m N p : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hR : Γ ⊢[PRAAx] integerCells R m)
    (hB : Γ ⊢[PRAAx] integerCells B m) (hPosB : Γ ⊢[PRAAx] positive (scalarDet B m))
    (hProd : Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct R B m) (diagonal (naturalPoint N) m m) m)
    (hN : Γ ⊢[PRAAx] neg (rem N p ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem (detDisc R m) p ≐ zero) :=
  prime_to_scalar hp
    (scalarDet_nonneg_signed hR (positive_det_of_product_pos hR hB hProd (one_le_of_rem_nz hN) hPosB))
    (scalarDet_integer hB) hProd hN

/-! ## Section 4: Kronecker Product Tables and Laws -/

def kronProduct (A B m2 n2 r c : PTm n) : PTm n :=
  qmul (cell A (quo r m2) (quo c n2)) (cell B (rem r m2) (rem c n2))

def kronBody : PTm 3 :=
  kronProduct (fstT (fstT (var 2))) (sndT (fstT (var 2)))
    (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

def kron (A B m1 n1 m2 n2 : PTm n) : PTm n :=
  table kronBody (m1 * m2) (n1 * n2) (pairT (pairT A B) (pairT m2 n2))

def isKronRow (K A B n1 m2 n2 i1 : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m2) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift n1)) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift n2))) ⟶
        cell (Syn.shift (Syn.shift (Syn.shift K)))
          (Syn.shift (Syn.shift (Syn.shift m2)) * Syn.shift (Syn.shift (Syn.shift i1)) + var 2)
          (Syn.shift (Syn.shift (Syn.shift n2)) * var 1 + var 0) ≐
        qmul (cell (Syn.shift (Syn.shift (Syn.shift A))) (Syn.shift (Syn.shift (Syn.shift i1))) (var 1))
             (cell (Syn.shift (Syn.shift (Syn.shift B))) (var 2) (var 0)))))

def isKron (K A B m1 n1 m2 n2 : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m1) ⟶
    isKronRow (Syn.shift K) (Syn.shift A) (Syn.shift B)
      (Syn.shift n1) (Syn.shift m2) (Syn.shift n2) (var 0))

ipra_subst kronProduct [subst_qmul, subst_cell, subst_ap2]
ipra_subst kron [subst_table, subst_pairT, PTm.subst_mul]
ipra_subst isKronRow [Syn.subst_shift, Syn.shift_subst, subst_cell, subst_qmul, PTm.subst_mul, PTm.subst_add]
ipra_subst isKron [Syn.subst_shift, Syn.shift_subst, subst_isKronRow]

private theorem kron_lt_mul {i1 m1 i2 m2 : PTm n}
    (hi1 : Γ ⊢[PRAAx] lt i1 m1) (hi2 : Γ ⊢[PRAAx] lt i2 m2) :
    Γ ⊢[PRAAx] lt (m2 * i1 + i2) (m1 * m2) := by
  let d1 := monus m1 (succ i1)
  let d2 := monus m2 (succ i2)
  have h1 := eq_add_of_le hi1
  have h2 := eq_add_of_le hi2
  have hStep1 : Γ ⊢[PRAAx] m1 * m2 ≐ (m2 * i1 + m2) + m2 * d1 :=
    (congrMul h1 (.eqRefl m2)).eqTrans
      ((congrMul (congrAdd (succ_eq_add_one i1) (.eqRefl d1)) (.eqRefl m2)).eqTrans (by ipra_ring))
  have hStep2 : Γ ⊢[PRAAx] (m2 * i1 + m2) + m2 * d1 ≐ (m2 * i1 + ((i2 + one) + d2)) + m2 * d1 :=
    congrAdd (congrAdd (.eqRefl _) (h2.eqTrans (congrAdd (succ_eq_add_one i2) (.eqRefl d2)))) (.eqRefl _)
  have hStep3 : Γ ⊢[PRAAx] (m2 * i1 + ((i2 + one) + d2)) + m2 * d1 ≐
      succ (m2 * i1 + i2) + (d2 + m2 * d1) :=
    (by ipra_ring : Γ ⊢[PRAAx] (m2 * i1 + ((i2 + one) + d2)) + m2 * d1 ≐
        ((m2 * i1 + i2) + one) + (d2 + m2 * d1)).eqTrans
      (congrAdd (succ_eq_add_one _).eqSymm (.eqRefl _))
  exact le_of_eq_add (hStep1.eqTrans (hStep2.eqTrans hStep3))

private theorem kron_body_at (A B m2 n2 r c : PTm n) :
    Γ ⊢[PRAAx] inst3 kronBody r c (pairT (pairT A B) (pairT m2 n2)) ≐
      kronProduct A B m2 n2 r c := by
  have h1 := fst_pair (Γ := Γ) (pairT A B) (pairT m2 n2)
  have h2 := snd_pair (Γ := Γ) (pairT A B) (pairT m2 n2)
  have hA := (congrFst h1).eqTrans (fst_pair A B)
  have hB := (congrSnd h1).eqTrans (snd_pair A B)
  have hm2 := (congrFst h2).eqTrans (fst_pair m2 n2)
  have hn2 := (congrSnd h2).eqTrans (snd_pair m2 n2)
  simp only [inst3, kronBody, subst_kronProduct, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact qmul_congr
    (by ipra_congr (cell (var 0) (quo (var 1) (var 2)) (quo (var 3) (var 4)) : PTm 5)
      with [hA, .eqRefl r, hm2, .eqRefl c, hn2] using [subst_cell, subst_ap2])
    (by ipra_congr (cell (var 0) (rem (var 1) (var 2)) (rem (var 3) (var 4)) : PTm 5)
      with [hB, .eqRefl r, hm2, .eqRefl c, hn2] using [subst_cell, subst_ap2])

theorem kron_read (A B m1 n1 m2 n2 i1 i2 j1 j2 : PTm n)
    (hi1 : Γ ⊢[PRAAx] lt i1 m1) (hi2 : Γ ⊢[PRAAx] lt i2 m2)
    (hj1 : Γ ⊢[PRAAx] lt j1 n1) (hj2 : Γ ⊢[PRAAx] lt j2 n2) :
    Γ ⊢[PRAAx] cell (kron A B m1 n1 m2 n2) (m2 * i1 + i2) (n2 * j1 + j2) ≐
      qmul (cell A i1 j1) (cell B i2 j2) := by
  have hr := kron_lt_mul hi1 hi2
  have hc := kron_lt_mul hj1 hj2
  have hLook := (table_lookup kronBody (m1 * m2) (n1 * n2) (pairT (pairT A B) (pairT m2 n2))
    (m2 * i1 + i2) (n2 * j1 + j2) hr hc).eqTrans (kron_body_at A B m2 n2 _ _)
  have hQR := div_mod_unique_at (succ_pred_of_lt hi2) (.eqRefl (m2 * i1 + i2)) hi2
  have hQC := div_mod_unique_at (succ_pred_of_lt hj2) (.eqRefl (n2 * j1 + j2)) hj2
  have hA : Γ ⊢[PRAAx] cell A (quo (m2 * i1 + i2) m2) (quo (n2 * j1 + j2) n2) ≐ cell A i1 j1 := by
    ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl A, hQR.andE₁, hQC.andE₁] using [subst_cell]
  have hB : Γ ⊢[PRAAx] cell B (rem (m2 * i1 + i2) m2) (rem (n2 * j1 + j2) n2) ≐ cell B i2 j2 := by
    ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl B, hQR.andE₂, hQC.andE₂] using [subst_cell]
  exact hLook.eqTrans (qmul_congr hA hB)

theorem kron_isKron (A B m1 n1 m2 n2 : PTm n) :
    Γ ⊢[PRAAx] isKron (kron A B m1 n1 m2 n2) A B m1 n1 m2 n2 := by
  unfold isKron
  ipra_enter [hi1] using [subst_kron, subst_isKronRow]
  unfold isKronRow
  ipra_enter [hi2] with [hi1] using [subst_kron, subst_cell, subst_qmul]
  ipra_enter [hj1] with [hi1, hi2] using [subst_kron, subst_cell, subst_qmul]
  ipra_enter [hj2] with [hi1, hi2, hj1] using [subst_kron, subst_cell, subst_qmul]
  exact kron_read _ _ _ _ _ _ _ _ _ _ hi1 hi2 hj1 hj2

private theorem subst_up_shift {n m : ℕ} (σ : Fin n → PTm m) (t : PTm n) :
    Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t) := by
  rw [Syn.subst_shift, Syn.shift_subst]; simp only [Syn.up_succ]

theorem isKron_read {K A B m1 n1 m2 n2 i1 i2 j1 j2 : PTm n}
    (h : Γ ⊢[PRAAx] isKron K A B m1 n1 m2 n2)
    (hi1 : Γ ⊢[PRAAx] lt i1 m1) (hi2 : Γ ⊢[PRAAx] lt i2 m2)
    (hj1 : Γ ⊢[PRAAx] lt j1 n1) (hj2 : Γ ⊢[PRAAx] lt j2 n2) :
    Γ ⊢[PRAAx] cell K (m2 * i1 + i2) (n2 * j1 + j2) ≐ qmul (cell A i1 j1) (cell B i2 j2) := by
  have hRow : Γ ⊢[PRAAx] isKronRow K A B n1 m2 n2 i1 := by
    ipra_elim h at i1 with [hi1] using [isKron]
  have h1 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift n1) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift n2)) ⟶
        cell (Syn.shift (Syn.shift K))
          (Syn.shift (Syn.shift m2) * Syn.shift (Syn.shift i1) + Syn.shift (Syn.shift i2))
          (Syn.shift (Syn.shift n2) * var 1 + var 0) ≐
        qmul (cell (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift i1)) (var 1))
             (cell (Syn.shift (Syn.shift B)) (Syn.shift (Syn.shift i2)) (var 0)))) := by
    ipra_elim hRow at i2 with [hi2] using [isKronRow, subst_cell, subst_qmul, subst_up_shift]
  have h2 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift n2) ⟶
      cell (Syn.shift K) (Syn.shift m2 * Syn.shift i1 + Syn.shift i2)
        (Syn.shift n2 * Syn.shift j1 + var 0) ≐
      qmul (cell (Syn.shift A) (Syn.shift i1) (Syn.shift j1))
           (cell (Syn.shift B) (Syn.shift i2) (var 0))) := by
    ipra_elim h1 at j1 with [hj1] using [subst_cell, subst_qmul, subst_up_shift]
  ipra_elim h2 at j2 with [hj2] using [subst_cell, subst_qmul]

private theorem lt_factor_right {r m1 m2 : PTm n} (hr : Γ ⊢[PRAAx] lt r (m1 * m2)) :
    Γ ⊢[PRAAx] m2 ≐ succ (pred m2) := by
  refine .orE (zero_or_succ m2) ?_ Prf.hyp0
  have hm0 : (m2 ≐ zero) :: Γ ⊢[PRAAx] lt r zero :=
    lt_congr (.eqRefl r)
      ((by ipra_congr (var 0 * var 1 : PTm 2) with [.eqRefl m1, Prf.hyp0] :
        (m2 ≐ zero) :: Γ ⊢[PRAAx] m1 * m2 ≐ m1 * zero).eqTrans (mul_zero m1))
      hr.wk
  exact .botE _ (lt_irrefl _ _ (lt_of_le_of_lt (zero_le r) hm0))

theorem isKron_at {K A B m1 n1 m2 n2 r c : PTm n}
    (h : Γ ⊢[PRAAx] isKron K A B m1 n1 m2 n2)
    (hr : Γ ⊢[PRAAx] lt r (m1 * m2)) (hc : Γ ⊢[PRAAx] lt c (n1 * n2)) :
    Γ ⊢[PRAAx] cell K r c ≐ qmul (cell A (quo r m2) (quo c n2)) (cell B (rem r m2) (rem c n2)) := by
  have hm2 := lt_factor_right hr
  have hn2 := lt_factor_right hc
  have hdr := div_mod_at (x := r) hm2
  have hdc := div_mod_at (x := c) hn2
  have hqR := Division.quo_lt_of_lt_mul hm2 (lt_congr (.eqRefl r) (mul_comm m1 m2) hr)
  have hqC := Division.quo_lt_of_lt_mul hn2 (lt_congr (.eqRefl c) (mul_comm n1 n2) hc)
  have hRead := isKron_read h hqR hdr.andE₂ hqC hdc.andE₂
  have hCellEq : Γ ⊢[PRAAx] cell K (m2 * quo r m2 + rem r m2) (n2 * quo c n2 + rem c n2) ≐ cell K r c := by
    ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl K, hdr.andE₁.eqSymm, hdc.andE₁.eqSymm] using [subst_cell]
  exact hCellEq.eqSymm.eqTrans hRead

theorem integerCells_of_isKron {K A B m1 m2 : PTm n}
    (hK : Γ ⊢[PRAAx] isKron K A B m1 m1 m2 m2)
    (hA : Γ ⊢[PRAAx] integerCells A m1) (hB : Γ ⊢[PRAAx] integerCells B m2) :
    Γ ⊢[PRAAx] integerCells K (m1 * m2) := by
  unfold integerCells integerRow
  ipra_enter [hi, hj] with [hK, hA, hB] using [subst_isIntCell, subst_cell, subst_isKron, subst_integerCells, PTm.subst_mul]
  exact isIntCell_congr (isKron_at hK hi hj).eqSymm
    (isIntCell_qmul
      (integerCells_at hA
        (Division.quo_lt_of_lt_mul (lt_factor_right hi) (lt_congr (.eqRefl _) (mul_comm _ _) hi))
        (Division.quo_lt_of_lt_mul (lt_factor_right hj) (lt_congr (.eqRefl _) (mul_comm _ _) hj)))
      (integerCells_at hB (div_mod_at (lt_factor_right hi)).andE₂ (div_mod_at (lt_factor_right hj)).andE₂))

theorem scalarCellsEqual_of_isKron {K1 K2 A1 A2 B1 B2 m1 m2 : PTm n}
    (h1 : Γ ⊢[PRAAx] isKron K1 A1 B1 m1 m1 m2 m2)
    (h2 : Γ ⊢[PRAAx] isKron K2 A2 B2 m1 m1 m2 m2)
    (hA : Γ ⊢[PRAAx] scalarCellsEqual A1 A2 m1)
    (hB : Γ ⊢[PRAAx] scalarCellsEqual B1 B2 m2) :
    Γ ⊢[PRAAx] scalarCellsEqual K1 K2 (m1 * m2) := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi, hj] with [h1, h2, hA, hB] using [subst_cell, subst_isKron, PTm.subst_mul]
  have e1 := isKron_at h1 hi hj
  have e2 := isKron_at h2 hi hj
  have hm2 := lt_factor_right hi
  have hqi := Division.quo_lt_of_lt_mul hm2 (lt_congr (.eqRefl _) (mul_comm _ _) hi)
  have hqj := Division.quo_lt_of_lt_mul hm2 (lt_congr (.eqRefl _) (mul_comm _ _) hj)
  have hri := (div_mod_at (x := var 1) hm2).andE₂
  have hrj := (div_mod_at (x := var 0) hm2).andE₂
  have hvA := scalar_cell_at _ _ _ _ _ hA hqi hqj
  have hvB := scalar_cell_at _ _ _ _ _ hB hri hrj
  exact value_equal_of_code (e1.eqTrans ((qmul_valueEqual hvA hvB).eqTrans e2.eqSymm))

private theorem scalarCellsEqual_of_same {A B m : PTm n} (h : Γ ⊢[PRAAx] same A B m m) :
    Γ ⊢[PRAAx] scalarCellsEqual A B m := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi, hj] with [h] using [subst_same]
  exact value_equal_of_code (read h hi hj)

theorem matrixProduct_of_isKron {K1 K2 A1 A2 B1 B2 m1 m2 : PTm n}
    (h1 : Γ ⊢[PRAAx] isKron K1 A1 A2 m1 m1 m2 m2)
    (h2 : Γ ⊢[PRAAx] isKron K2 B1 B2 m1 m1 m2 m2) :
    Γ ⊢[PRAAx] isKron (matrixProduct K1 K2 (m1 * m2))
      (matrixProduct A1 B1 m1) (matrixProduct A2 B2 m2) m1 m1 m2 m2 := by
  unfold isKron
  ipra_enter [hi1] with [h1, h2] using [subst_isKron, subst_matrixProduct, PTm.subst_mul, subst_isKronRow]
  unfold isKronRow
  ipra_enter [hi2] with [hi1, h1, h2] using [subst_isKron, subst_matrixProduct, PTm.subst_mul, subst_cell, subst_qmul]
  ipra_enter [hj1] with [hi1, hi2, h1, h2] using [subst_isKron, subst_matrixProduct, PTm.subst_mul, subst_cell, subst_qmul]
  ipra_enter [hj2] with [hi1, hi2, hj1, h1, h2] using [subst_isKron, subst_matrixProduct, PTm.subst_mul, subst_cell, subst_qmul]
  let s4 (t : PTm n) : PTm (n + 4) := Syn.shift (Syn.shift (Syn.shift (Syn.shift t)))
  let r := s4 m2 * var 3 + var 2
  let c := s4 m2 * var 1 + var 0
  have hr := kron_lt_mul hi1 hi2
  have hc := kron_lt_mul hj1 hj2
  have hProd := product_lookup (s4 K1) (s4 K2) (s4 m1 * s4 m2) r c hr hc
  let C := cell (matrixProduct (s4 A2) (s4 B2) (s4 m2)) (var 2) (var 0)
  have hProdA := product_lookup (s4 A1) (s4 B1) (s4 m1) (var 3) (var 1) hi1 hj1
  refine hProd.eqTrans ((GaussianRationalFiniteSum.sum_index_congr scalarBody (mul_comm (s4 m1) (s4 m2))
      (.eqRefl _)).eqTrans ((sum_blocks scalarBody (s4 m2) (s4 m1) _).eqTrans
        (Prf.eqTrans ?_ ((sum_multiply scalarBody C (s4 m1) (scalarData (s4 A1) (s4 B1) (var 3) (var 1))).eqTrans
          ((qmul_commutative C _).eqTrans (qmul_congr hProdA.eqSymm (.eqRefl C)))))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ (s4 m1) _ _ ?_
  ipra_enter [hk1] with [hi1, hi2, hj1, hj2, h1, h2]
    using [r, c, C, s4, subst_inst2, subst_pairT, PTm.subst_mul, PTm.subst_add,
      subst_scalarData, subst_cell, subst_matrixProduct, subst_isKron]
  let s5 (t : PTm n) : PTm (n + 5) := Syn.shift (s4 t)
  let r5 := s5 m2 * var 4 + var 3
  let c5 := s5 m2 * var 2 + var 1
  let C5 := cell (matrixProduct (s5 A2) (s5 B2) (s5 m2)) (var 3) (var 1)
  let fac := qmul (cell (s5 A1) (var 4) (var 0)) (cell (s5 B1) (var 0) (var 2))
  have hProdB := product_lookup (s5 A2) (s5 B2) (s5 m2) (var 3) (var 1) hi2 hj2
  refine (block_body_at scalarBody (s5 m2) (var 0) (scalarData (s5 K1) (s5 K2) r5 c5)).eqTrans
    (Prf.eqTrans ?_ ((sum_multiply scalarBody fac (s5 m2) (scalarData (s5 A2) (s5 B2) (var 3) (var 1))).eqTrans
      ((qmul_congr (.eqRefl fac) hProdB.eqSymm).eqTrans ((qmul_commutative fac C5).eqTrans
        ((qmul_congr (.eqRefl C5) (scalar_body_at (s5 A1) (s5 B1) (var 4) (var 2) (var 0)).eqSymm).eqTrans
          (multiply_body_at scalarBody C5 (var 0) _).eqSymm)))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ (s5 m2) _ _ ?_
  ipra_enter [hk2] with [hi1, hi2, hj1, hj2, hk1, h1, h2]
    using [r5, c5, fac, s5, s4, subst_inst2, subst_pairT, PTm.subst_mul, PTm.subst_add,
      subst_scalarData, subst_cell, subst_qmul, subst_isKron]
  let s6 (t : PTm n) : PTm (n + 6) := Syn.shift (s5 t)
  let r6 := s6 m2 * var 5 + var 4
  let c6 := s6 m2 * var 3 + var 2
  let fac6 := qmul (cell (s6 A1) (var 5) (var 1)) (cell (s6 B1) (var 1) (var 3))
  exact (LeanProofs.IPRA.inst2_offB_pair scalarBody (var 0) (s6 m2 * var 1)
      (scalarData (s6 K1) (s6 K2) r6 c6)).eqTrans
    ((scalar_body_at (s6 K1) (s6 K2) r6 c6 (s6 m2 * var 1 + var 0)).eqTrans
      ((qmul_congr (isKron_read h1 hi1 hi2 hk1 hk2) (isKron_read h2 hk1 hk2 hj1 hj2)).eqTrans
        ((qmul_middle_swap _ _ _ _).eqTrans
          ((qmul_congr (.eqRefl fac6) (scalar_body_at (s6 A2) (s6 B2) (var 4) (var 2) (var 0)).eqSymm).eqTrans
            (multiply_body_at scalarBody fac6 (var 0) _).eqSymm))))

theorem gram_kron {K A B b1 m1 b2 m2 : PTm n}
    (hK : Γ ⊢[PRAAx] isKron K A B b1 m1 b2 m2) :
    Γ ⊢[PRAAx] isKron (gram K (b1 * b2) (m1 * m2))
      (gram A b1 m1) (gram B b2 m2) m1 m1 m2 m2 := by
  unfold isKron
  ipra_enter [hi1] with [hK] using [subst_isKron, subst_gram, PTm.subst_mul, subst_isKronRow]
  unfold isKronRow
  ipra_enter [hi2] with [hi1, hK] using [subst_isKron, subst_gram, PTm.subst_mul, subst_cell, subst_qmul]
  ipra_enter [hj1] with [hi1, hi2, hK] using [subst_isKron, subst_gram, PTm.subst_mul, subst_cell, subst_qmul]
  ipra_enter [hj2] with [hi1, hi2, hj1, hK] using [subst_isKron, subst_gram, PTm.subst_mul, subst_cell, subst_qmul]
  let s4 (t : PTm n) : PTm (n + 4) := Syn.shift (Syn.shift (Syn.shift (Syn.shift t)))
  let r := s4 m2 * var 3 + var 2
  let c := s4 m2 * var 1 + var 0
  have hr := kron_lt_mul hi1 hi2
  have hc := kron_lt_mul hj1 hj2
  have hCell := right_map_cell (adjoint (s4 K) (s4 b1 * s4 b2) (s4 m1 * s4 m2))
    (s4 K) (s4 m1 * s4 m2) (s4 b1 * s4 b2) (s4 m1 * s4 m2) r c hr hc
  have hGramA := right_map_cell (adjoint (s4 A) (s4 b1) (s4 m1))
    (s4 A) (s4 m1) (s4 b1) (s4 m1) (var 3) (var 1) hi1 hj1
  let C := cell (gram (s4 B) (s4 b2) (s4 m2)) (var 2) (var 0)
  unfold gram weightedGram
  refine hCell.eqTrans ((GaussianRationalFiniteSum.sum_index_congr scalarBody (mul_comm (s4 b1) (s4 b2))
      (.eqRefl _)).eqTrans ((sum_blocks scalarBody (s4 b2) (s4 b1) _).eqTrans
        (Prf.eqTrans ?_ ((sum_multiply scalarBody C (s4 b1)
            (scalarData (adjoint (s4 A) (s4 b1) (s4 m1)) (s4 A) (var 3) (var 1))).eqTrans
          ((qmul_commutative C _).eqTrans (qmul_congr hGramA.eqSymm (.eqRefl C)))))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ (s4 b1) _ _ ?_
  ipra_enter [hk1] with [hi1, hi2, hj1, hj2, hK]
    using [r, c, C, s4, subst_inst2, subst_pairT, PTm.subst_mul, PTm.subst_add,
      subst_scalarData, subst_adjoint, subst_cell, subst_gram, subst_isKron]
  let s5 (t : PTm n) : PTm (n + 5) := Syn.shift (s4 t)
  let r5 := s5 m2 * var 4 + var 3
  let c5 := s5 m2 * var 2 + var 1
  let C5 := cell (gram (s5 B) (s5 b2) (s5 m2)) (var 3) (var 1)
  let fac := qmul (cell (adjoint (s5 A) (s5 b1) (s5 m1)) (var 4) (var 0)) (cell (s5 A) (var 0) (var 2))
  have hGramB := right_map_cell (adjoint (s5 B) (s5 b2) (s5 m2))
    (s5 B) (s5 m2) (s5 b2) (s5 m2) (var 3) (var 1) hi2 hj2
  refine (block_body_at scalarBody (s5 b2) (var 0)
      (scalarData (adjoint (s5 K) (s5 b1 * s5 b2) (s5 m1 * s5 m2)) (s5 K) r5 c5)).eqTrans
    (Prf.eqTrans ?_ ((sum_multiply scalarBody fac (s5 b2)
        (scalarData (adjoint (s5 B) (s5 b2) (s5 m2)) (s5 B) (var 3) (var 1))).eqTrans
      ((qmul_congr (.eqRefl fac) hGramB.eqSymm).eqTrans ((qmul_commutative fac C5).eqTrans
        ((qmul_congr (.eqRefl C5)
            (scalar_body_at (adjoint (s5 A) (s5 b1) (s5 m1)) (s5 A) (var 4) (var 2) (var 0)).eqSymm).eqTrans
          (multiply_body_at scalarBody C5 (var 0) _).eqSymm)))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ (s5 b2) _ _ ?_
  ipra_enter [hk2] with [hi1, hi2, hj1, hj2, hk1, hK]
    using [r5, c5, fac, s5, s4, subst_inst2, subst_pairT, PTm.subst_mul, PTm.subst_add,
      subst_scalarData, subst_adjoint, subst_cell, subst_qmul, subst_isKron]
  let s6 (t : PTm n) : PTm (n + 6) := Syn.shift (s5 t)
  let r6 := s6 m2 * var 5 + var 4
  let c6 := s6 m2 * var 3 + var 2
  let k6 := s6 b2 * var 1 + var 0
  let fac6 := qmul (cell (adjoint (s6 A) (s6 b1) (s6 m1)) (var 5) (var 1)) (cell (s6 A) (var 1) (var 3))
  have hk' := kron_lt_mul hk1 hk2
  have hr' := kron_lt_mul hi1 hi2
  have hAdjK := adjoint_at (s6 K) (s6 b1 * s6 b2) (s6 m1 * s6 m2) k6 r6 hk' hr'
  have hKrR := isKron_read hK hk1 hk2 hi1 hi2
  have hKrC := isKron_read hK hk1 hk2 hj1 hj2
  have hAdjA := adjoint_at (s6 A) (s6 b1) (s6 m1) (var 1) (var 5) hk1 hi1
  have hAdjB := adjoint_at (s6 B) (s6 b2) (s6 m2) (var 0) (var 4) hk2 hi2
  have hPtK := (point_congr hKrR).eqTrans ((point_mul _ _).eqTrans (qmul_congr hAdjA.eqSymm hAdjB.eqSymm))
  exact (LeanProofs.IPRA.inst2_offB_pair scalarBody (var 0) (s6 b2 * var 1)
      (scalarData (adjoint (s6 K) (s6 b1 * s6 b2) (s6 m1 * s6 m2)) (s6 K) r6 c6)).eqTrans
    ((scalar_body_at (adjoint (s6 K) (s6 b1 * s6 b2) (s6 m1 * s6 m2)) (s6 K) r6 c6 k6).eqTrans
      ((qmul_congr (hAdjK.eqTrans hPtK) hKrC).eqTrans ((qmul_middle_swap _ _ _ _).eqTrans
        ((qmul_congr (.eqRefl fac6)
            (scalar_body_at (adjoint (s6 B) (s6 b2) (s6 m2)) (s6 B) (var 4) (var 2) (var 0)).eqSymm).eqTrans
          (multiply_body_at scalarBody fac6 (var 0) _).eqSymm))))

private theorem eq_or_ne_nat (a b : PTm n) : Γ ⊢[PRAAx] (a ≐ b) ⋎ neg (a ≐ b) := by
  refine .orE (le_total a b) ?_ ?_
  · refine .orE (lt_or_eq_of_le (Prf.hyp0 : le a b :: Γ ⊢[PRAAx] le a b)) ?_ (.orI₁ Prf.hyp0)
    refine .orI₂ (.impI ?_)
    exact lt_irrefl _ _ (lt_congr Prf.hyp0 (.eqRefl b) Prf.hyp1)
  · refine .orE (lt_or_eq_of_le (Prf.hyp0 : le b a :: Γ ⊢[PRAAx] le b a)) ?_ (.orI₁ Prf.hyp0.eqSymm)
    refine .orI₂ (.impI ?_)
    exact lt_irrefl _ _ (lt_congr (.eqRefl b) Prf.hyp0 Prf.hyp1)

private theorem delta_kron_mul (m2 i j : PTm n) (hm2 : Γ ⊢[PRAAx] m2 ≐ succ (pred m2)) :
    Γ ⊢[PRAAx] qmul (GaussianRationalFiberVandermonde.delta (quo i m2) (quo j m2))
        (GaussianRationalFiberVandermonde.delta (rem i m2) (rem j m2)) ≐
      GaussianRationalFiberVandermonde.delta i j := by
  have hdr := div_mod_at (x := i) hm2
  have hdc := div_mod_at (x := j) hm2
  let i1 := quo i m2
  let i2 := rem i m2
  let j1 := quo j m2
  let j2 := rem j m2
  refine .orE (eq_or_ne_nat i1 j1) ?_ ?_
  · refine .orE (eq_or_ne_nat i2 j2) ?_ ?_
    · have hMid : (i2 ≐ j2) :: (i1 ≐ j1) :: Γ ⊢[PRAAx] m2 * i1 + i2 ≐ m2 * j1 + j2 := by
        ipra_congr (var 0 * var 1 + var 2 : PTm 3) with [.eqRefl m2, Prf.hyp1, Prf.hyp0]
      have heq : (i2 ≐ j2) :: (i1 ≐ j1) :: Γ ⊢[PRAAx] i ≐ j :=
        hdr.andE₁.wk.wk.eqTrans (hMid.eqTrans hdc.andE₁.wk.wk.eqSymm)
      exact (qmul_congr (delta_equal _ _ Prf.hyp1) (delta_equal _ _ Prf.hyp0)).eqTrans
        ((qmul_one_right _ qone_canonical).eqTrans (delta_equal _ _ heq).eqSymm)
    · refine (qmul_congr (.eqRefl _) (delta_unequal _ _ Prf.hyp0)).eqTrans
        ((qmul_zero_right _).eqTrans (delta_unequal _ _ (.impI ?_)).eqSymm)
      have hDec : (i ≐ j) :: neg (i2 ≐ j2) :: (i1 ≐ j1) :: Γ ⊢[PRAAx] m2 * i1 + i2 ≐ m2 * j1 + j2 :=
        hdr.andE₁.wk.wk.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans hdc.andE₁.wk.wk.wk)
      exact .impE Prf.hyp1 (euclid_unique hDec hdr.andE₂.wk.wk.wk hdc.andE₂.wk.wk.wk).andE₂
  · refine (qmul_congr (delta_unequal _ _ Prf.hyp0) (.eqRefl _)).eqTrans
      ((qmul_zero_left _).eqTrans (delta_unequal _ _ (.impI ?_)).eqSymm)
    have hDec : (i ≐ j) :: neg (i1 ≐ j1) :: Γ ⊢[PRAAx] m2 * i1 + i2 ≐ m2 * j1 + j2 :=
      hdr.andE₁.wk.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans hdc.andE₁.wk.wk)
    exact .impE Prf.hyp1 (euclid_unique hDec hdr.andE₂.wk.wk hdc.andE₂.wk.wk).andE₁

theorem matrixProduct_kron_diagonal {K1 K2 A1 A2 B1 B2 m1 m2 d1 d2 : PTm n}
    (h1 : Γ ⊢[PRAAx] isKron K1 A1 A2 m1 m1 m2 m2)
    (h2 : Γ ⊢[PRAAx] isKron K2 B1 B2 m1 m1 m2 m2)
    (hd1 : Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct A1 B1 m1) (diagonal (naturalPoint d1) m1 m1) m1)
    (hd2 : Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct A2 B2 m2) (diagonal (naturalPoint d2) m2 m2) m2) :
    Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct K1 K2 (m1 * m2))
      (diagonal (naturalPoint (d1 * d2)) (m1 * m2) (m1 * m2)) (m1 * m2) := by
  have hProdKron := matrixProduct_of_isKron h1 h2
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hr, hc] with [hProdKron, hd1, hd2]
    using [subst_cell, subst_matrixProduct, GaussianScalarDiagonalDeterminant.subst_diagonal,
      subst_naturalPoint, subst_isKron, PTm.subst_mul]
  let s2 (t : PTm n) : PTm (n + 2) := Syn.shift (Syn.shift t)
  have hm2 := lt_factor_right hr
  have hdr := div_mod_at (x := var 1) hm2
  have hdc := div_mod_at (x := var 0) hm2
  have hqi := Division.quo_lt_of_lt_mul hm2 (lt_congr (.eqRefl _) (mul_comm _ _) hr)
  have hqj := Division.quo_lt_of_lt_mul hm2 (lt_congr (.eqRefl _) (mul_comm _ _) hc)
  have hCellK := isKron_at hProdKron hr hc
  have hv1 := scalar_cell_at _ _ _ _ _ hd1 hqi hqj
  have hv2 := scalar_cell_at _ _ _ _ _ hd2 hdr.andE₂ hdc.andE₂
  have hDiag1 := (diagonal_lookup (naturalPoint (s2 d1)) (s2 m1) (s2 m1) _ _ hqi hqj).eqTrans
    (qmul_congr (.eqRefl _) (GaussianScalarDiagonalDeterminant.weight_upper _ _ _ hqi))
  have hDiag2 := (diagonal_lookup (naturalPoint (s2 d2)) (s2 m2) (s2 m2) _ _ hdr.andE₂ hdc.andE₂).eqTrans
    (qmul_congr (.eqRefl _) (GaussianScalarDiagonalDeterminant.weight_upper _ _ _ hdr.andE₂))
  have hDiagOut := (diagonal_lookup (naturalPoint (s2 d1 * s2 d2)) (s2 m1 * s2 m2) (s2 m1 * s2 m2) _ _ hr hc).eqTrans
    (qmul_congr (.eqRefl _) (GaussianScalarDiagonalDeterminant.weight_upper _ _ _ hr))
  have hValMul := hCellK.eqTrans ((qmul_valueEqual hv1 hv2).eqTrans
    ((qmul_congr hDiag1 hDiag2).eqTrans (qmul_middle_swap _ _ _ _)))
  have hEqDiag := hValMul.eqTrans
    ((qmul_congr (delta_kron_mul (s2 m2) (var 1) (var 0) hm2) (natural_point_mul (s2 d1) (s2 d2))).eqTrans
      hDiagOut.eqSymm)
  exact value_equal_of_code hEqDiag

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

#print axioms scalarDet_integer
#print axioms positive_scalarDet_gram
#print axioms matrixProduct_kron_diagonal
#print axioms block_mul_adjBlock
#print axioms adjBlock_gram
#print axioms block_kron_discriminant_coprime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedKroneckerDeterminant


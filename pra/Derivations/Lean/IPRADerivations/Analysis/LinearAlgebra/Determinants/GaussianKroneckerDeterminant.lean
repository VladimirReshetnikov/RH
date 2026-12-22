import IPRADerivations.Foundations.DivisionBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIntegerCells
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalMultiples
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantDivisors
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianLatticeGeometry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianKroneckerProduct
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScalarDeterminantGaussianEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowMinorGram

/-! # Kronecker products and integral Gaussian determinants

Prove the integrality and positivity criteria for the determinant
and their compatibility with Kronecker products of tables. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedKroneckerDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.DivisionBounds (rectangle_bounds)
open GaussianIntegerCells (integerRect integerRect_at subst_integerRect rightMap_same_matrixProduct)
open GaussianNaturalMultiples (signed_natural)
open GaussianIntegerCell (denominatorOf_congr isIntCell_embed isIntCell_nonneg_signed)
open RationalSupMetric (numeratorOf subst_denominatorOf)
open RationalGaussianEmbedding (embed embed_congr)
open GaussianPositiveRealArithmetic
  (positive positive_congr positive_multiply positive_sum positiveTerms positive_natural positive_embed
   subst_positive)
open GaussianRationalNormSquareTransport (actual_squared_norm)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalMetric (qnormSq_represents)
open GaussianRationalConjugation (point point_congr point_mul)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul subst_naturalPoint)
open GaussianRationalL1 (raw_represents raw_den_positive)
open GaussianRationalValueEquality
  (valueEqual value_equal_of_code value_equal_refl recode_equal_of_equal_values qmul_right_recode_equal)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalMatrixFiniteSums
  (scalarData scalarBody scalar_body_at matrixProduct subst_scalarData subst_matrixProduct)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr
  scalar_cell_at subst_scalarDet)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianScalarRectangularDeterminant (rectangularProduct)
open GaussianRightMapCode (right_map_rectangular)
open GaussianScalarDiagonalDeterminant (diagonal diagonal_lookup)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open SourceCoefficientReductionSignedScalar (signed signed_congr)
open SpreadOrthogonalProjector (adjoint gram adjoint_at subst_adjoint subst_gram)
open SpreadMatrixTrace (same row read subst_same)
open SpreadNeighborDeterminantDivisor (scalar_balance scalar_product_det prime_to_scalar)
open TerminalRowWeightedGram (weightedAdjoint weightedGram weighted_adjoint_at subst_weightedAdjoint)
open TerminalRowMinorGram (crossGram exteriorWeight exteriorData exterior_gram_at minorPairTable)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Basic Helpers -/

private theorem norm_positive (q : PTm n) : Γ ⊢[PRAAx] positive (qmul q (point q)) := by
  have hd := raw_den_positive (Γ := Γ) q
  exact positive_congr (actual_squared_norm q).eqSymm
    (positive_embed _
      (GaussianRationalL1.nonnegative_of_representation _ _ _ (Common.one_le_mul _ _ hd hd)
        (qnormSq_represents _ _ _ hd (raw_represents _))))

private theorem qmul_valueEqual {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] valueEqual a a') (hb : Γ ⊢[PRAAx] valueEqual b b') :
    Γ ⊢[PRAAx] qmul a b ≐ qmul a' b' := by
  have h1 : Γ ⊢[PRAAx] qmul a b ≐ qmul a b' :=
    qmul_right_recode_equal a b b' (recode_equal_of_equal_values b b' hb)
  have h2 : Γ ⊢[PRAAx] qmul b' a ≐ qmul b' a' :=
    qmul_right_recode_equal b' a a' (recode_equal_of_equal_values a a' ha)
  exact ipra_chain [h1, qmul_commutative a b', h2, qmul_commutative b' a']

theorem scalarCellsEqual_refl (A : PTm n) (m : PTm n) :
    Γ ⊢[PRAAx] scalarCellsEqual A A m := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi, hj]
  exact value_equal_refl _

/-! ## Section 1: Entrywise Integer Cells and Integer Determinants -/

export GaussianIntegerCell
  (isIntCell subst_isIntCell isIntCell_congr isIntCell_signed eq_signed_of_isIntCell
   isIntCell_natural isIntCell_qzero isIntCell_qone isIntCell_qnegative isIntCell_qadd isIntCell_qmul)

export GaussianIntegerCells
  (integerRow integerCells subst_integerRow subst_integerCells integerCells_at integerCells_matrixProduct)

def detPos (A m : PTm n) : PTm n := (numeratorOf (fstT (scalarDet A m))).pos
def detNeg (A m : PTm n) : PTm n := (numeratorOf (fstT (scalarDet A m))).neg
def detDisc (A m : PTm n) : PTm n := monus (detPos A m) (detNeg A m)

ipra_subst [detPos, detNeg] [numeratorOf, ZT.subst, subst_fstT, subst_scalarDet]
ipra_subst detDisc [detPos, detNeg]

private def reTable (A m : PTm n) : PTm n :=
  table (fstT (cell (var 2) (var 0) (var 1))) m m A

ipra_subst reTable [subst_table]

private theorem reTable_at (A m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (reTable A m) i j ≐ fstT (cell A i j) := by
  ipra_table hi hj [subst_cell]

theorem isIntCell_scalarDet {A m : PTm n} (h : Γ ⊢[PRAAx] integerCells A m) :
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
  have hEqMat : Γ ⊢[PRAAx] scalarCellsEqual A (RationalRowSpanGaussianEmbedding.matrix R m m) m := by
    unfold scalarCellsEqual scalarRowEqual
    ipra_enter [hi, hj] with [h] using [R, subst_cell, RationalRowSpanGaussianEmbedding.subst_matrix, subst_reTable]
    have hc := integerCells_at h hi hj
    have hLook := RationalRowSpanGaussianEmbedding.matrix_lookup
      (reTable (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift m)))
      (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m)) (var 1) (var 0) hi hj
    have hr := reTable_at (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift m)) (var 1) (var 0) hi hj
    exact value_equal_of_code (ipra_chain [hc.andE₂, ← embed_congr hr, ← hLook])
  have hDetEq : Γ ⊢[PRAAx] scalarDet A m ≐ embed d :=
    ipra_chain [scalar_det_congr _ _ m hEqMat,
      ← RationalScalarDeterminantGaussianEmbedding.determinant_embedding R m]
  exact isIntCell_congr hDetEq.eqSymm (isIntCell_embed hDenD)

theorem scalarDet_integer {A m : PTm n} (h : Γ ⊢[PRAAx] integerCells A m) :
    Γ ⊢[PRAAx] scalarDet A m ≐ signed (detPos A m) (detNeg A m) :=
  eq_signed_of_isIntCell (isIntCell_scalarDet h)

theorem scalarDet_nonneg_signed {A m : PTm n} (h : Γ ⊢[PRAAx] integerCells A m)
    (hp : Γ ⊢[PRAAx] positive (scalarDet A m)) :
    Γ ⊢[PRAAx] scalarDet A m ≐ signed (detDisc A m) zero :=
  isIntCell_nonneg_signed (isIntCell_scalarDet h) hp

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
    (ipra_chain [← qmul_congr (.eqRefl c) (qmul_commutative (point q) q),
      ← qmul_associative c (point q) q, ← qmul_congr ha (.eqRefl q),
      ← scalar_body_at (weightedAdjoint w (Syn.shift A) (Syn.shift b) (Syn.shift M) (Syn.shift x))
        (Syn.shift A) (Syn.shift i) (Syn.shift i) (var 0)])
    (positive_multiply _ _ (positive_natural _) (norm_positive q))

theorem positive_scalarDet_gram (A b N : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] positive (scalarDet (gram A b N) N) := by
  let w1 : PTm 2 := one
  let A0 := RationalArithmetic.select (zero : PTm n) A A
  let W0 := crossGram w1 A0 A0 b N zero
  have hSel : Γ ⊢[PRAAx] A0 ≐ A := RationalArithmetic.select_zero zero A A (.eqRefl zero)
  have hCross : Γ ⊢[PRAAx] W0 ≐ gram A b N := by
    refine Prf.eqTrans ?_ (right_map_rectangular (weightedAdjoint w1 A b N zero) A b N).eqSymm
    unfold W0 crossGram
    ipra_congr (rectangularProduct (weightedAdjoint w1 (var 0) (var 1) (var 2) zero)
        (var 0) (var 1) (var 2) : PTm 3)
      with [hSel, .eqRefl b, .eqRefl N]
      using [GaussianScalarRectangularDeterminant.subst_rectangularProduct, subst_weightedAdjoint]
  have hDet : Γ ⊢[PRAAx] scalarDet W0 N ≐ scalarDet (gram A b N) N := by
    ipra_congr_app scalarDet [hCross, .eqRefl N] using [subst_scalarDet]
  have hExt : Γ ⊢[PRAAx] cell (weightedGram (exteriorWeight w1) (minorPairTable A A b N)
      (pw b N) two (exteriorData b N zero)) zero zero ≐ scalarDet W0 N :=
    exterior_gram_at w1 A A b N zero zero zero hb l02 l02
  exact positive_congr (hExt.eqTrans hDet)
    (positive_weighted_gram_diag (Γ := Γ) (exteriorWeight w1) (minorPairTable A A b N)
      (pw b N) two (exteriorData b N zero) zero (l02 (Γ := Γ)))

/-! ## Section 3: Positivity Transfer and Prime-Divisor Exclusion -/

private theorem one_le_of_rem_nz {N p : PTm n} (h : Γ ⊢[PRAAx] neg (rem N p ≐ zero)) :
    Γ ⊢[PRAAx] le one N :=
  OrderTactics.one_le_of_ne_zero (.impI (h.wk.impE
    ((congrAp2 remF Prf.hyp0 (.eqRefl p)).eqTrans (rem_zero p))))

theorem positive_det_of_product_pos {R B m N : PTm n}
    (hR : Γ ⊢[PRAAx] integerCells R m) (hB : Γ ⊢[PRAAx] integerCells B m)
    (hProd : Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct R B m) (diagonal (naturalPoint N) m m) m)
    (hN : Γ ⊢[PRAAx] le one N) (hPosB : Γ ⊢[PRAAx] positive (scalarDet B m)) :
    Γ ⊢[PRAAx] positive (scalarDet R m) := by
  have product : Γ ⊢[PRAAx]
      qmul (signed (detPos R m) (detNeg R m)) (signed (detDisc B m) zero) ≐ signed (pw N m) zero :=
    ipra_chain [← qmul_congr (scalarDet_integer hR) (scalarDet_nonneg_signed hB hPosB),
      ← scalar_det_multiply R B m, scalar_product_det hProd]
  -- The two products differ by N^m ≥ 1, so the positive part is larger.
  have strict : Γ ⊢[PRAAx] lt (detNeg R m * detDisc B m) (detPos R m * detDisc B m) := by
    ipra_le sl (pw_one_le hN m) with -natEq (scalar_balance product)
  have bound := le_of_lt (Order.lt_of_mul_lt_mul_right strict)
  have diff : Γ ⊢[PRAAx] detPos R m + zero ≐ detDisc R m + detNeg R m :=
    ipra_chain [add_zero _, eq_add_of_le bound, add_comm _ _]
  exact positive_congr (ipra_chain [← signed_natural (detDisc R m),
    ← signed_congr diff, ← scalarDet_integer hR]) (positive_natural _)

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

export GaussianKroneckerProduct
  (kronProduct kronBody kron isKronRow isKron subst_kronProduct subst_kron subst_isKronRow
    subst_isKron kron_read kron_isKron isKron_read isKron_at rightMap_of_isKron)
open GaussianKroneckerProduct (kron_lt_mul lt_factor_right)

theorem integerRect_of_isKron {K A B m1 n1 m2 n2 : PTm n}
    (hK : Γ ⊢[PRAAx] isKron K A B m1 n1 m2 n2)
    (hA : Γ ⊢[PRAAx] integerRect A m1 n1) (hB : Γ ⊢[PRAAx] integerRect B m2 n2) :
    Γ ⊢[PRAAx] integerRect K (m1 * m2) (n1 * n2) := by
  unfold integerRect integerRow
  ipra_enter [hi, hj] with [hK, hA, hB]
    using [subst_isIntCell, subst_cell, subst_isKron, subst_integerRect, PTm.subst_mul]
  have r := rectangle_bounds _ _ _ hi
  have c := rectangle_bounds _ _ _ hj
  exact isIntCell_congr (isKron_at hK hi hj).eqSymm
    (isIntCell_qmul (integerRect_at hA r.andE₁ c.andE₁) (integerRect_at hB r.andE₂ c.andE₂))

theorem integerCells_of_isKron {K A B m1 m2 : PTm n}
    (hK : Γ ⊢[PRAAx] isKron K A B m1 m1 m2 m2)
    (hA : Γ ⊢[PRAAx] integerCells A m1) (hB : Γ ⊢[PRAAx] integerCells B m2) :
    Γ ⊢[PRAAx] integerCells K (m1 * m2) :=
  integerRect_of_isKron hK hA hB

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
  have r := rectangle_bounds _ _ _ hi
  have c := rectangle_bounds _ _ _ hj
  have hvA := scalar_cell_at _ _ _ _ _ hA r.andE₁ c.andE₁
  have hvB := scalar_cell_at _ _ _ _ _ hB r.andE₂ c.andE₂
  exact value_equal_of_code (ipra_chain [e1, qmul_valueEqual hvA hvB, ← e2])

/-- The two factors determine every entry of a rectangular Kronecker product. -/
theorem same_of_isKron {K K' A A' B B' m1 n1 m2 n2 : PTm n}
    (h : Γ ⊢[PRAAx] isKron K A B m1 n1 m2 n2)
    (h' : Γ ⊢[PRAAx] isKron K' A' B' m1 n1 m2 n2)
    (ha : Γ ⊢[PRAAx] same A A' m1 n1) (hb : Γ ⊢[PRAAx] same B B' m2 n2) :
    Γ ⊢[PRAAx] same K K' (m1 * m2) (n1 * n2) := by
  unfold same row
  ipra_enter [hi, hj] with [h, h', ha, hb] using [subst_isKron, subst_same, subst_cell, PTm.subst_mul]
  have r := rectangle_bounds _ _ _ hi
  have c := rectangle_bounds _ _ _ hj
  exact ipra_chain [isKron_at h hi hj,
    qmul_congr (read ha r.andE₁ c.andE₁) (read hb r.andE₂ c.andE₂), ← isKron_at h' hi hj]

theorem isKron_congr_same {K K' A A' B B' m1 n1 m2 n2 : PTm n}
    (h : Γ ⊢[PRAAx] isKron K A B m1 n1 m2 n2)
    (hk : Γ ⊢[PRAAx] same K K' (m1 * m2) (n1 * n2))
    (ha : Γ ⊢[PRAAx] same A A' m1 n1) (hb : Γ ⊢[PRAAx] same B B' m2 n2) :
    Γ ⊢[PRAAx] isKron K' A' B' m1 n1 m2 n2 := by
  unfold isKron isKronRow
  ipra_enter [hi1, hi2, hj1, hj2] with [h, hk, ha, hb]
    using [subst_isKron, subst_same, subst_cell, subst_qmul, PTm.subst_mul, PTm.subst_add]
  exact ipra_chain [← read hk (kron_lt_mul hi1 hi2) (kron_lt_mul hj1 hj2),
    isKron_read h hi1 hi2 hj1 hj2, qmul_congr (read ha hi1 hj1) (read hb hi2 hj2)]

theorem adjoint_of_isKron {K A B m1 n1 m2 n2 : PTm n}
    (h : Γ ⊢[PRAAx] isKron K A B m1 n1 m2 n2) :
    Γ ⊢[PRAAx] isKron (adjoint K (m1 * m2) (n1 * n2))
      (adjoint A m1 n1) (adjoint B m2 n2) n1 m1 n2 m2 := by
  unfold isKron isKronRow
  ipra_enter [hi1, hi2, hj1, hj2] with [h]
    using [subst_isKron, subst_adjoint, subst_cell, subst_qmul, PTm.subst_mul, PTm.subst_add]
  exact ipra_chain [adjoint_at _ _ _ _ _ (kron_lt_mul hj1 hj2) (kron_lt_mul hi1 hi2),
    point_congr (isKron_read h hj1 hj2 hi1 hi2), point_mul _ _,
    ← qmul_congr (adjoint_at _ _ _ _ _ hj1 hi1) (adjoint_at _ _ _ _ _ hj2 hi2)]

theorem matrixProduct_of_isKron {K1 K2 A1 A2 B1 B2 m1 m2 : PTm n}
    (h1 : Γ ⊢[PRAAx] isKron K1 A1 A2 m1 m1 m2 m2)
    (h2 : Γ ⊢[PRAAx] isKron K2 B1 B2 m1 m1 m2 m2) :
    Γ ⊢[PRAAx] isKron (matrixProduct K1 K2 (m1 * m2))
      (matrixProduct A1 B1 m1) (matrixProduct A2 B2 m2) m1 m1 m2 m2 :=
  isKron_congr_same (rightMap_of_isKron h1 h2) (rightMap_same_matrixProduct K1 K2 (m1 * m2))
    (rightMap_same_matrixProduct A1 B1 m1) (rightMap_same_matrixProduct A2 B2 m2)

theorem gram_kron {K A B b1 m1 b2 m2 : PTm n}
    (hK : Γ ⊢[PRAAx] isKron K A B b1 m1 b2 m2) :
    Γ ⊢[PRAAx] isKron (gram K (b1 * b2) (m1 * m2))
      (gram A b1 m1) (gram B b2 m2) m1 m1 m2 m2 :=
  rightMap_of_isKron (adjoint_of_isKron hK) hK

theorem delta_kron_mul (m2 i j : PTm n) (hm2 : Γ ⊢[PRAAx] m2 ≐ succ (pred m2)) :
    Γ ⊢[PRAAx] qmul (GaussianRationalFiberVandermonde.delta (quo i m2) (quo j m2))
        (GaussianRationalFiberVandermonde.delta (rem i m2) (rem j m2)) ≐
      GaussianRationalFiberVandermonde.delta i j := by
  refine .orE (eq_or_ne i j) ?_ ?_
  · exact (qmul_congr
        (delta_equal _ _ (congrAp2 quoF Prf.hyp0 (.eqRefl m2)))
        (delta_equal _ _ (congrAp2 remF Prf.hyp0 (.eqRefl m2)))).eqTrans
      ((qmul_one_right qone qone_canonical).eqTrans (delta_equal _ _ Prf.hyp0).eqSymm)
  · refine Prf.eqTrans ?_ (delta_unequal _ _ Prf.hyp0).eqSymm
    refine .orE (eq_or_ne (quo i m2) (quo j m2)) ?_ ?_
    · refine (qmul_congr (.eqRefl _) (delta_unequal _ _ (.impI ?_))).eqTrans (qmul_zero_right _)
      have hi := (div_mod_at (x := i) hm2).andE₁
      have hj := (div_mod_at (x := j) hm2).andE₁
      exact .impE Prf.hyp2 (hi.wk.wk.wk.eqTrans
        ((congrAdd (congrMul (.eqRefl m2) Prf.hyp1) Prf.hyp0).eqTrans hj.wk.wk.wk.eqSymm))
    · exact (qmul_congr (delta_unequal _ _ Prf.hyp0) (.eqRefl _)).eqTrans (qmul_zero_left _)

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
  exact value_equal_of_code (ipra_chain [hCellK, qmul_valueEqual hv1 hv2, qmul_congr hDiag1 hDiag2,
    qmul_shuffle _ _ _ _,
    qmul_congr (delta_kron_mul (s2 m2) (var 1) (var 0) hm2) (natural_point_mul (s2 d1) (s2 d2)),
    ← hDiagOut])

#print axioms scalarDet_integer
#print axioms positive_scalarDet_gram
#print axioms integerRect_of_isKron
#print axioms same_of_isKron
#print axioms adjoint_of_isKron
#print axioms rightMap_of_isKron
#print axioms matrixProduct_kron_diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedKroneckerDeterminant

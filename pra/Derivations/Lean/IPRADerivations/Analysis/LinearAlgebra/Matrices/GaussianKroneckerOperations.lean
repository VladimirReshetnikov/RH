import IPRADerivations.Core.Chain
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianKroneckerDeterminant

/-! # Kronecker products of coded Gaussian matrices

Pass from the entrywise relation to table identities. The product and adjoint
laws use the same rectangular results as the Gram matrix calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.GaussianKroneckerOperations

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.DivisionBounds (rectangle_bounds)
open GaussianRationalConjugation (point_negative point_one)
open GaussianRationalMetric (qnegative)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalHorner (qzero qmul canonical_congr qmul_canonical subst_qzero)
open GaussianRationalConjugation (point)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianRationalSyntheticDivision
  (qzero_canonical qmul_congr qadd_congr qsub_congr qmul_zero_left qmul_zero_right)
open GaussianReciprocalHorner (qadd_zero_right qmul_associative)
open GaussianScalarDiagonalDeterminant (diagonal diagonal_lookup weight_upper subst_diagonal)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalValueEquality (value_equal_of_code recode_equal_of_equal_values)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianScalarDeterminant
  (scalarCellsEqual scalarRowEqual scalar_cell_at subst_scalarCellsEqual)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianIntegerCell (isIntCell_congr isIntCell_qzero)
open GaussianIntegerCells
  (integerCells integerRow subst_integerCells rightMap_same_matrixProduct matrixProduct_canonical)
open SpreadCodedKroneckerDeterminant
  (kron subst_kron isKron isKron_at kron_isKron same_of_isKron adjoint_of_isKron
   rightMap_of_isKron delta_kron_mul integerCells_of_isKron scalarCellsEqual_of_isKron
   gram_kron matrixProduct_kron_diagonal)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same row read flip chain pre post star reverse_product subst_same)
open SpreadOrthogonalProjector (adjoint gram subst_gram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Diagonal matrices and equality of coded entries -/

theorem point_qnegative_qone :
    Γ ⊢[PRAAx] point (qnegative (qone : PTm n)) ≐ qnegative qone :=
  (point_negative qone).eqTrans (RationalGaussianEmbedding.negative_congr point_one)

theorem scalarCellsEqual_of_same (A B m : PTm n)
    (h : Γ ⊢[PRAAx] same A B m m) :
    Γ ⊢[PRAAx] scalarCellsEqual A B m := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi, hj] with [h] using [subst_same]
  exact value_equal_of_code (read h hi hj)

theorem same_of_scalarCellsEqual {A B m : PTm n}
    (hEq : Γ ⊢[PRAAx] scalarCellsEqual A B m)
    (hA : Γ ⊢[PRAAx] canonicalCells A m m)
    (hB : Γ ⊢[PRAAx] canonicalCells B m m) :
    Γ ⊢[PRAAx] same A B m m := by
  unfold same row
  ipra_enter [hi, hj] with [hEq, hA, hB]
    using [subst_scalarCellsEqual, subst_canonicalCells, subst_cell]
  have hRecA := recode_eq _ (canonical_at hA hi hj)
  have hRecB := recode_eq _ (canonical_at hB hi hj)
  have hRecEq := recode_equal_of_equal_values _ _ (scalar_cell_at _ _ _ _ _ hEq hi hj)
  exact hRecA.eqSymm.eqTrans (hRecEq.eqTrans hRecB)

theorem diagonal_same_matScale_id (c m : PTm n) :
    Γ ⊢[PRAAx] same (diagonal c m m) (matScale c (matId m) m m) m m := by
  unfold same row
  ipra_enter [hi, hj] using [subst_diagonal, subst_matScale, subst_matId]
  exact (diagonal_lookup _ _ _ _ _ hi hj).eqTrans
    ((qmul_congr (.eqRefl _) (weight_upper _ _ _ hi)).eqTrans
      ((qmul_commutative _ _).eqTrans
        ((matScale_at _ _ _ _ _ _ hi hj).eqTrans
          (qmul_congr (.eqRefl _) (matId_at _ _ _ hi hj))).eqSymm))

theorem diagonal_canonical (c m : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (diagonal c m m) m m :=
  canonical_of_same (diagonal_same_matScale_id c m) (matScale_canonical c (matId m) m m)

theorem rightMap_scale_id_of_product_diagonal {A B c m : PTm n}
    (h : Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct A B m) (diagonal c m m) m) :
    Γ ⊢[PRAAx] same (rightMap A B m m m) (matScale c (matId m) m m) m m :=
  chain (rightMap_same_matrixProduct A B m)
    (chain (same_of_scalarCellsEqual h (matrixProduct_canonical A B m) (diagonal_canonical c m))
      (diagonal_same_matScale_id c m))

theorem rightMap_commute_of_self_adjoint {G A δ N : PTm n}
    (hG : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hδ : Γ ⊢[PRAAx] point δ ≐ δ)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matScale δ (matId N) N N) N N) :
    Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale δ (matId N) N N) N N := by
  have h1 := chain (star hGA) (self_adjoint_scale hδ (adjoint_id N))
  have h2 := chain (reverse_product G A N N N) (chain (post (adjoint G N N) N hA) (pre A N hG))
  exact chain (flip h2) h1

theorem self_adjoint_diagonal {c m : PTm n} (hc : Γ ⊢[PRAAx] point c ≐ c) :
    Γ ⊢[PRAAx] same (adjoint (diagonal c m m) m m) (diagonal c m m) m m := by
  have h := diagonal_same_matScale_id (Γ := Γ) c m
  exact chain (star h) (chain (self_adjoint_scale hc (adjoint_id m)) (flip h))



/-! ## Zero matrices -/

def matZero (M N : PTm n) : PTm n := table qzero M N zero

ipra_subst matZero [subst_table, subst_qzero]

theorem matZero_at (M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (matZero M N) i j ≐ qzero :=
  (table_lookup qzero M N zero i j hi hj).eqTrans
    (by simp only [subst_qzero]; exact .eqRefl _)

theorem matZero_canonical (M N : PTm n) : Γ ⊢[PRAAx] canonicalCells (matZero M N) M N := by
  unfold canonicalCells SpreadCodedMatrixAlgebra.canonicalRow
  ipra_enter [hi, hj] using [subst_matZero]
  exact canonical_congr (matZero_at _ _ _ _ hi hj) qzero_canonical

theorem integerCells_matZero (M : PTm n) : Γ ⊢[PRAAx] integerCells (matZero M M) M := by
  unfold integerCells integerRow
  ipra_enter [hi, hj] using [subst_matZero, subst_cell]
  exact isIntCell_congr (matZero_at _ _ _ _ hi hj).eqSymm isIntCell_qzero

theorem matAdd_zero_right {A M N : PTm n} (hA : Γ ⊢[PRAAx] canonicalCells A M N) :
    Γ ⊢[PRAAx] same (matAdd A (matZero M N) M N) A M N := by
  unfold same row
  ipra_enter [hi, hj] with [hA] using [subst_matAdd, subst_matZero, subst_canonicalCells]
  exact (matAdd_at _ _ _ _ _ _ hi hj).eqTrans
    ((qadd_congr (.eqRefl _) (matZero_at _ _ _ _ hi hj)).eqTrans
      (qadd_zero_right _ (canonical_at hA hi hj)))

theorem matAdd_zero_left {A M N : PTm n} (hA : Γ ⊢[PRAAx] canonicalCells A M N) :
    Γ ⊢[PRAAx] same (matAdd (matZero M N) A M N) A M N :=
  chain (matAdd_comm (matZero M N) A M N) (matAdd_zero_right hA)

/-- Scaling any coded rectangle by zero gives the zero table entrywise. -/
theorem matScale_zero (A M N : PTm n) :
    Γ ⊢[PRAAx] same (matScale qzero A M N) (matZero M N) M N := by
  unfold same row
  ipra_enter [hi, hj] using [subst_matScale, subst_qzero, subst_matZero]
  exact ipra_chain [matScale_at _ _ _ _ _ _ hi hj, qmul_zero_left _, (matZero_at _ _ _ _ hi hj).eqSymm]

/-- Move the scalar zero out of either factor. No canonicality is required. -/
theorem rightMap_zero_left (A M N K : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (matZero M N) A M N K) (matZero M K) M K :=
  ipra_chain chain [post A K (flip (matScale_zero (matZero M N) M N)),
    rightMap_scale_left _ _ _ _ _ _, matScale_zero _ M K]

theorem rightMap_zero_right (A M N K : PTm n) :
    Γ ⊢[PRAAx] same (rightMap A (matZero N K) M N K) (matZero M K) M K :=
  ipra_chain chain [pre A M (flip (matScale_zero (matZero N K) N K)),
    rightMap_scale_right _ _ _ _ _ _, matScale_zero _ M K]

#print axioms rightMap_zero_left
#print axioms rightMap_zero_right

/-! ## Matrix operations on Kronecker products -/

theorem kron_at {A B m1 n1 m2 n2 r c : PTm n}
    (hr : Γ ⊢[PRAAx] lt r (m1 * m2)) (hc : Γ ⊢[PRAAx] lt c (n1 * n2)) :
    Γ ⊢[PRAAx] cell (kron A B m1 n1 m2 n2) r c ≐
      qmul (cell A (quo r m2) (quo c n2)) (cell B (rem r m2) (rem c n2)) :=
  isKron_at (kron_isKron A B m1 n1 m2 n2) hr hc

/-- Read a Kronecker entry at indices already reduced to the coordinates of a block. -/
theorem kron_read_at (A B : PTm n) {m₁ n₁ m₂ n₂ i₁ i₂ j₁ j₂ r c : PTm n}
    (hi₁ : Γ ⊢[PRAAx] lt i₁ m₁) (hi₂ : Γ ⊢[PRAAx] lt i₂ m₂)
    (hj₁ : Γ ⊢[PRAAx] lt j₁ n₁) (hj₂ : Γ ⊢[PRAAx] lt j₂ n₂)
    (hr : Γ ⊢[PRAAx] m₂ * i₁ + i₂ ≐ r) (hc : Γ ⊢[PRAAx] n₂ * j₁ + j₂ ≐ c) :
    Γ ⊢[PRAAx] cell (kron A B m₁ n₁ m₂ n₂) r c ≐ qmul (cell A i₁ j₁) (cell B i₂ j₂) :=
  (GaussianScalarColumnSelection.cell_congr (.eqRefl (kron A B m₁ n₁ m₂ n₂)) hr hc).eqSymm.eqTrans
    (SpreadCodedKroneckerDeterminant.kron_read A B m₁ n₁ m₂ n₂ i₁ i₂ j₁ j₂ hi₁ hi₂ hj₁ hj₂)

theorem kron_canonical (A B m1 n1 m2 n2 : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (kron A B m1 n1 m2 n2) (m1 * m2) (n1 * n2) := by
  unfold canonicalCells SpreadCodedMatrixAlgebra.canonicalRow
  ipra_enter [hi, hj] using [subst_kron, PTm.subst_mul, subst_cell]
  exact canonical_congr (kron_at hi hj) (qmul_canonical _ _)

theorem self_adjoint_kron {K A B m1 m2 : PTm n}
    (hK : Γ ⊢[PRAAx] isKron K A B m1 m1 m2 m2)
    (hA : Γ ⊢[PRAAx] same (adjoint A m1 m1) A m1 m1)
    (hB : Γ ⊢[PRAAx] same (adjoint B m2 m2) B m2 m2) :
    Γ ⊢[PRAAx] same (adjoint K (m1 * m2) (m1 * m2)) K (m1 * m2) (m1 * m2) :=
  same_of_isKron (adjoint_of_isKron hK) hK hA hB

theorem kron_same_of_same {A1 A2 B1 B2 m1 m2 : PTm n}
    (hA : Γ ⊢[PRAAx] same A1 A2 m1 m1) (hB : Γ ⊢[PRAAx] same B1 B2 m2 m2) :
    Γ ⊢[PRAAx] same (kron A1 B1 m1 m1 m2 m2) (kron A2 B2 m1 m1 m2 m2) (m1 * m2) (m1 * m2) :=
  same_of_isKron (kron_isKron _ _ _ _ _ _) (kron_isKron _ _ _ _ _ _) hA hB

theorem kron_matId (m1 m2 : PTm n) :
    Γ ⊢[PRAAx] same (kron (matId m1) (matId m2) m1 m1 m2 m2) (matId (m1 * m2)) (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hi, hj] using [subst_kron, subst_matId, PTm.subst_mul]
  have r := rectangle_bounds _ _ _ hi
  have c := rectangle_bounds _ _ _ hj
  have hm := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right
    (le_trans (Common.one_le_succ _) hi))
  exact (kron_at hi hj).eqTrans
    ((qmul_congr (matId_at _ _ _ r.andE₁ c.andE₁) (matId_at _ _ _ r.andE₂ c.andE₂)).eqTrans
      ((delta_kron_mul _ _ _ hm).eqTrans (matId_at _ _ _ hi hj).eqSymm))

theorem rightMap_kron (A1 A2 B1 B2 m1 m2 : PTm n) :
    Γ ⊢[PRAAx]
      same (rightMap (kron A1 A2 m1 m1 m2 m2) (kron B1 B2 m1 m1 m2 m2) (m1 * m2) (m1 * m2) (m1 * m2))
        (kron (rightMap A1 B1 m1 m1 m1) (rightMap A2 B2 m2 m2 m2) m1 m1 m2 m2) (m1 * m2) (m1 * m2) :=
  same_of_isKron (rightMap_of_isKron (kron_isKron A1 A2 m1 m1 m2 m2)
    (kron_isKron B1 B2 m1 m1 m2 m2)) (kron_isKron _ _ _ _ _ _)
    (same_refl _ _ _) (same_refl _ _ _)

theorem adjoint_kron (A B m1 m2 : PTm n) :
    Γ ⊢[PRAAx]
      same (adjoint (kron A B m1 m1 m2 m2) (m1 * m2) (m1 * m2))
        (kron (adjoint A m1 m1) (adjoint B m2 m2) m1 m1 m2 m2) (m1 * m2) (m1 * m2) :=
  same_of_isKron (adjoint_of_isKron (kron_isKron A B m1 m1 m2 m2))
    (kron_isKron _ _ _ _ _ _) (same_refl _ _ _) (same_refl _ _ _)

theorem matAdd_kron_left (A1 A2 B m1 m2 : PTm n) :
    Γ ⊢[PRAAx]
      same (matAdd (kron A1 B m1 m1 m2 m2) (kron A2 B m1 m1 m2 m2) (m1 * m2) (m1 * m2))
        (kron (matAdd A1 A2 m1 m1) B m1 m1 m2 m2) (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hr, hc] using [subst_matAdd, subst_kron, PTm.subst_mul]
  have r := rectangle_bounds _ _ _ hr
  have cBound := rectangle_bounds _ _ _ hc
  refine ((matAdd_at _ _ _ _ _ _ hr hc).eqTrans
      (qadd_congr (kron_at hr hc)
        (kron_at hr hc))).eqTrans
    (Prf.eqTrans ?_ ((kron_at hr hc).eqTrans
      (qmul_congr (matAdd_at _ _ _ _ _ _ r.andE₁ cBound.andE₁) (.eqRefl _))).eqSymm)
  ipra_gauss_eq

theorem matAdd_kron_right (A B1 B2 m1 m2 : PTm n) :
    Γ ⊢[PRAAx]
      same (matAdd (kron A B1 m1 m1 m2 m2) (kron A B2 m1 m1 m2 m2) (m1 * m2) (m1 * m2))
        (kron A (matAdd B1 B2 m2 m2) m1 m1 m2 m2) (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hr, hc] using [subst_matAdd, subst_kron, PTm.subst_mul]
  have r := rectangle_bounds _ _ _ hr
  have cBound := rectangle_bounds _ _ _ hc
  refine ((matAdd_at _ _ _ _ _ _ hr hc).eqTrans
      (qadd_congr (kron_at hr hc)
        (kron_at hr hc))).eqTrans
    (Prf.eqTrans ?_ ((kron_at hr hc).eqTrans
      (qmul_congr (.eqRefl _) (matAdd_at _ _ _ _ _ _ r.andE₂ cBound.andE₂))).eqSymm)
  exact (GaussianRationalCoefficientScaling.qmul_add _ _ _).eqSymm

theorem matScale_kron_left (c A B m1 m2 : PTm n) :
    Γ ⊢[PRAAx]
      same (matScale c (kron A B m1 m1 m2 m2) (m1 * m2) (m1 * m2))
        (kron (matScale c A m1 m1) B m1 m1 m2 m2) (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hr, hc] using [subst_matScale, subst_kron, PTm.subst_mul]
  have r := rectangle_bounds _ _ _ hr
  have cBound := rectangle_bounds _ _ _ hc
  refine ((matScale_at _ _ _ _ _ _ hr hc).eqTrans
      (qmul_congr (.eqRefl _) (kron_at hr hc))).eqTrans
    (Prf.eqTrans ?_ ((kron_at hr hc).eqTrans
      (qmul_congr (matScale_at _ _ _ _ _ _ r.andE₁ cBound.andE₁) (.eqRefl _))).eqSymm)
  exact (qmul_associative _ _ _).eqSymm

theorem matScale_kron_right (c A B m1 m2 : PTm n) :
    Γ ⊢[PRAAx]
      same (matScale c (kron A B m1 m1 m2 m2) (m1 * m2) (m1 * m2))
        (kron A (matScale c B m2 m2) m1 m1 m2 m2) (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hr, hc] using [subst_matScale, subst_kron, PTm.subst_mul]
  have r := rectangle_bounds _ _ _ hr
  have cBound := rectangle_bounds _ _ _ hc
  refine ((matScale_at _ _ _ _ _ _ hr hc).eqTrans
      (qmul_congr (.eqRefl _) (kron_at hr hc))).eqTrans
    (Prf.eqTrans ?_ ((kron_at hr hc).eqTrans
      (qmul_congr (.eqRefl _) (matScale_at _ _ _ _ _ _ r.andE₂ cBound.andE₂))).eqSymm)
  exact commute_nested _ _ _

theorem matSub_kron_left (A1 A2 B m1 m2 : PTm n) :
    Γ ⊢[PRAAx]
      same (matSub (kron A1 B m1 m1 m2 m2) (kron A2 B m1 m1 m2 m2) (m1 * m2) (m1 * m2))
        (kron (matSub A1 A2 m1 m1) B m1 m1 m2 m2) (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hr, hc] using [subst_matSub, subst_kron, PTm.subst_mul]
  have r := rectangle_bounds _ _ _ hr
  have cBound := rectangle_bounds _ _ _ hc
  refine ((matSub_at _ _ _ _ _ _ hr hc).eqTrans
      (qsub_congr (kron_at hr hc)
        (kron_at hr hc))).eqTrans
    (Prf.eqTrans ?_ ((kron_at hr hc).eqTrans
      (qmul_congr (matSub_at _ _ _ _ _ _ r.andE₁ cBound.andE₁) (.eqRefl _))).eqSymm)
  ipra_gauss_eq

theorem matSub_kron_right (A B1 B2 m1 m2 : PTm n) :
    Γ ⊢[PRAAx]
      same (matSub (kron A B1 m1 m1 m2 m2) (kron A B2 m1 m1 m2 m2) (m1 * m2) (m1 * m2))
        (kron A (matSub B1 B2 m2 m2) m1 m1 m2 m2) (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hr, hc] using [subst_matSub, subst_kron, PTm.subst_mul]
  have r := rectangle_bounds _ _ _ hr
  have cBound := rectangle_bounds _ _ _ hc
  refine ((matSub_at _ _ _ _ _ _ hr hc).eqTrans
      (qsub_congr (kron_at hr hc)
        (kron_at hr hc))).eqTrans
    (Prf.eqTrans ?_ ((kron_at hr hc).eqTrans
      (qmul_congr (.eqRefl _) (matSub_at _ _ _ _ _ _ r.andE₂ cBound.andE₂))).eqSymm)
  ipra_gauss_eq

theorem kron_matZero_right (A m1 m2 : PTm n) :
    Γ ⊢[PRAAx] same (kron A (matZero m2 m2) m1 m1 m2 m2) (matZero (m1 * m2) (m1 * m2)) (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hr, hc] using [subst_kron, subst_matZero, PTm.subst_mul]
  have r := rectangle_bounds _ _ _ hr
  have cBound := rectangle_bounds _ _ _ hc
  exact ((kron_at hr hc).eqTrans
      ((qmul_congr (.eqRefl _) (matZero_at _ _ _ _ r.andE₂ cBound.andE₂)).eqTrans (qmul_zero_right _))).eqTrans
    (matZero_at _ _ _ _ hr hc).eqSymm

/-! ## Integral matrices with scaled Gram inverses -/

/-- Integral matrices `C, G` of width `w` with `C G = q I` and `G = M* M` for a `q × w` matrix `M`. -/
def inverseBlock (w q C G M : PTm n) : Fm PTm n :=
  le one w ⋏ le one q ⋏ integerCells C w ⋏ integerCells G w ⋏
  scalarCellsEqual G (gram M q w) w ⋏
  scalarCellsEqual (matrixProduct C G w) (diagonal (naturalPoint q) w w) w

ipra_subst inverseBlock [subst_integerCells, subst_scalarCellsEqual, subst_matrixProduct,
  subst_gram, subst_diagonal, subst_naturalPoint, one]

/-- Both the scaled inverse and its Gram presentation are preserved by Kronecker products. -/
theorem inverseBlock_kron {w q C G M w' q' C' G' M' : PTm n}
    (h : Γ ⊢[PRAAx] inverseBlock w q C G M) (h' : Γ ⊢[PRAAx] inverseBlock w' q' C' G' M') :
    Γ ⊢[PRAAx] inverseBlock (w * w') (q * q') (kron C C' w w w' w')
      (kron G G' w w w' w') (kron M M' q w q' w') := by
  unfold inverseBlock at h h' ⊢
  ipra_rcases h as ⟨hw, hq, hC, hG, hGram, hProd⟩
  ipra_rcases h' as ⟨hw', hq', hC', hG', hGram', hProd'⟩
  have kc := kron_isKron (Γ := Γ) C C' w w w' w'
  have kg := kron_isKron (Γ := Γ) G G' w w w' w'
  have km := kron_isKron (Γ := Γ) M M' q w q' w'
  ipra_split!
  · exact Common.one_le_mul _ _ hw hw'
  · exact Common.one_le_mul _ _ hq hq'
  · exact integerCells_of_isKron kc hC hC'
  · exact integerCells_of_isKron kg hG hG'
  · exact scalarCellsEqual_of_isKron kg (gram_kron km) hGram hGram'
  · exact matrixProduct_kron_diagonal kc kg hProd hProd'

/-! ## Equality by four equally sized blocks -/

theorem block_zero_index (W x : PTm n) : Γ ⊢[PRAAx] W * zero + x ≐ x := by ipra_ring

theorem block_one_index (W x : PTm n) : Γ ⊢[PRAAx] W * one + x ≐ W + x := by ipra_ring

theorem lt_two_mul_left {i W : PTm n} (hi : Γ ⊢[PRAAx] lt i W) :
    Γ ⊢[PRAAx] lt i (two * W) := by ipra_le! with [hi]

theorem lt_two_mul_right {i W : PTm n} (hi : Γ ⊢[PRAAx] lt i W) :
    Γ ⊢[PRAAx] lt (W + i) (two * W) := by ipra_le! with [hi]

private theorem block_side {i W : PTm n} (hi : Γ ⊢[PRAAx] lt i (two * W)) :
    Γ ⊢[PRAAx] lt i W ⋎ ((i ≐ W + monus i W) ⋏ lt (monus i W) W) := by
  refine .orE (lt_or_le i W) (.orI₁ Prf.hyp0) (.orI₂ (.andI (eq_add_of_le Prf.hyp0) ?_))
  exact Order.monus_lt_of_le_of_lt_add Prf.hyp0 (lt_congr (.eqRefl _) (by ipra_ring) hi.wk)

def blockEq00 (A B W : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift W) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift W)) ⟶
      cell (Syn.shift (Syn.shift A)) (var 1) (var 0) ≐
        cell (Syn.shift (Syn.shift B)) (var 1) (var 0)))

ipra_subst blockEq00 [Syn.subst_up_shift, subst_cell]

def blockEq01 (A B W : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift W) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift W)) ⟶
      cell (Syn.shift (Syn.shift A)) (var 1) (Syn.shift (Syn.shift W) + var 0) ≐
        cell (Syn.shift (Syn.shift B)) (var 1) (Syn.shift (Syn.shift W) + var 0)))

ipra_subst blockEq01 [Syn.subst_up_shift, subst_cell, PTm.subst_add]

def blockEq10 (A B W : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift W) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift W)) ⟶
      cell (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift W) + var 1) (var 0) ≐
        cell (Syn.shift (Syn.shift B)) (Syn.shift (Syn.shift W) + var 1) (var 0)))

ipra_subst blockEq10 [Syn.subst_up_shift, subst_cell, PTm.subst_add]

def blockEq11 (A B W : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift W) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift W)) ⟶
      cell (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift W) + var 1) (Syn.shift (Syn.shift W) + var 0) ≐
        cell (Syn.shift (Syn.shift B)) (Syn.shift (Syn.shift W) + var 1) (Syn.shift (Syn.shift W) + var 0)))

ipra_subst blockEq11 [Syn.subst_up_shift, subst_cell, PTm.subst_add]

theorem same_two_blocks {A B W : PTm n}
    (h00 : Γ ⊢[PRAAx] blockEq00 A B W)
    (h01 : Γ ⊢[PRAAx] blockEq01 A B W)
    (h10 : Γ ⊢[PRAAx] blockEq10 A B W)
    (h11 : Γ ⊢[PRAAx] blockEq11 A B W) :
    Γ ⊢[PRAAx] same A B (two * W) (two * W) := by
  unfold same row
  ipra_enter [hr, hc] with [h00, h01, h10, h11] using
    [subst_blockEq00, subst_blockEq01, subst_blockEq10, subst_blockEq11, subst_cell, PTm.subst_mul]
  ipra_scope [i, j] _ _ shifting [W]
  ipra_cases (block_side hr) as [u, v] with [hc, h00, h01, h10, h11]
  · ipra_cases (block_side hc) as [x, y] with [u, h00, h01]
    · ipra_specialize h00 at i as h with [u] using [blockEq00, Syn.subst_up_shift, subst_cell]
      ipra_specialize h at j as hij with [x] using [subst_cell]
      exact hij
    · ipra_rw [y.andE₁] using [subst_cell]
      ipra_specialize h01 at i as h with [u] using [blockEq01, Syn.subst_up_shift, subst_cell, PTm.subst_add]
      ipra_specialize h at (monus j W') as hij with [y.andE₂] using [subst_cell, PTm.subst_add]
      exact hij
  · ipra_cases (block_side hc) as [x, y] with [v, h10, h11]
    · ipra_rw [v.andE₁] using [subst_cell]
      ipra_specialize h10 at (monus i W') as h with [v.andE₂]
        using [blockEq10, Syn.subst_up_shift, subst_cell, PTm.subst_add]
      ipra_specialize h at j as hij with [x] using [subst_cell]
      exact hij
    · ipra_rw [v.andE₁, y.andE₁] using [subst_cell]
      ipra_specialize h11 at (monus i W') as h with [v.andE₂]
        using [blockEq11, Syn.subst_up_shift, subst_cell, PTm.subst_add]
      ipra_specialize h at (monus j W') as hij with [y.andE₂] using [subst_cell, PTm.subst_add]
      exact hij

#print axioms inverseBlock_kron
#print axioms same_two_blocks
#print axioms self_adjoint_diagonal
#print axioms kron_matId
#print axioms self_adjoint_kron
#print axioms rightMap_kron
#print axioms matScale_kron_right

end LeanProofs.IPRA.Analysis.GaussianKroneckerOperations

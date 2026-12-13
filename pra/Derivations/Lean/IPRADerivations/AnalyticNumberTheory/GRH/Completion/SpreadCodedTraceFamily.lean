import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedTowerBoxes
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalTransposeRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalFullRowInverse

/-!
# Variable-Rank Coded Trace-Form Classification and Two-Sided Isometry Inverses

Extends `SpreadCodedTowerBoxes` (completing the variable-rank lift of `Algebra/TraceFamily`) with:
1. Unconditional two-sided inverses for coded left-invertible matrices and coded isometries
   (`left_inverse_is_right_inverse`, `coded_isometry_two_sided_inverse`, `coded_isometry_reverse`)
   plus general two-form commutation (`coded_commute_of_two_forms_general`) with zero determinant
   or right-inverse hypotheses, specialized to `towerLattice s e`.
2. Coded arithmetic of the CM order `𝒪_K = ℤ[β]` (`β² - β + 2310 = 0`, discriminant `-9239`)
   and variable-rank Kronecker algebra (`omegaBlock`, `omegaBarBlock`, `omegaMat`, `omegaBarMat`,
   `blockIdMat`, `adjBlockIdMat`, `kron_block_pull_omega`, `tower_lattice_pull_omega`).
3. Variable-rank `𝒪_K`-linearity (`codedRealify`, `unrealify0`, `unrealify1`,
   `codedRealify_commute_omegaMat`, `codedRealify_of_commute_omegaMat`, `codedRealify_mul`,
   `adjoint_codedRealify_mul_blockId`).
4. Variable-rank classification of trace-form isometries as `𝒪_K`-Hermitian isometries
   (`codedTraceForm_pull`, `coded_trace_family_of_hermitian_isometry`,
   `coded_cm_hermitian_of_trace_family`, `tower_cm_hermitian_of_trace_family`,
   `tower_cm_automorphism_const_bound`).
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedTraceFamily

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open ComplexLogarithmRemainder (oneCode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation
  (point point_add point_sub point_mul point_zero point_one point_congr point_canonical subst_point)
open GaussianRationalFiberVandermonde
  (table table_lookup subst_table delta delta_canonical subst_delta)
open GaussianRationalFullRowInverse (inverse inverse_cell)
open GaussianRationalHorner
  (qzero qadd qmul canonical canonical_congr qadd_canonical qmul_canonical
   ofGaussian ofGaussian_canonical subst_qzero subst_qadd subst_qmul)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMatrixFiniteSums
  (matrixProduct scalarBody scalarData scalarDot subst_scalarData scalar_body_at
   sum_split deltaSum deltaBody delta_body_at sum_delta_canonical sum_zero_of_terms zeroTerms)
open GaussianRationalMetric
  (qsub qsub_canonical subst_qsub qnegative subst_qnegative qnegative_canonical)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_zero natural_point_one)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRankNullityCriterion (rank rank_bound)
open GaussianRationalRightInverseRank (identityCells identityRow)
open GaussianRationalRightMapRank (rightMap right_map_cell right_map_shape rank_right_map_le subst_rightMap)
open GaussianRationalRowIndependence (transpose transpose_shape transpose_lookup subst_transpose)
open GaussianRationalSyntheticDivision
  (qone qone_canonical qzero_canonical qmul_congr qsub_congr qadd_congr qmul_zero_left qmul_zero_right subst_qone)
open GaussianRationalTransposeRank (identity_rank)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qadd_zero_right)
open GaussianScalarColumnSelection (cell_congr)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open RationalGaussianEmbedding (embed_canonical)
open RationalSupMetric (numeratorOf)
open SpreadCodedCyclotomicGramInverse
  (iterWidth iterForm iter_spec ordinaryCycForm
   towerAlpha towerBeta towerLattice)
open SpreadCodedHermitianNewton (pull_congr)
open SpreadCodedKroneckerDeterminant
  (kron isKron kron_isKron kron_read isKron_at integerCells isIntCell subst_integerCells subst_integerRow
   integerCells_at isIntCell_congr isIntCell_qnegative isIntCell_qadd isIntCell_qmul isIntCell_qzero
   integerCells_block integerCells_adjBlock integerCells_of_isKron
   adjBlock subst_adjBlock subst_kron)
open SpreadCodedMatrixAlgebra
  (matAdd matSub matScale matId canonicalCells matAdd_at matSub_at matScale_at matId_at
   matAdd_canonical matSub_canonical matScale_canonical matId_canonical rightMap_canonical
   canonical_at canonical_of_same same_refl adjoint_canonical adjoint_id adjoint_add adjoint_sub adjoint_scale
   rightMap_id_left rightMap_id_right rightMap_add_left rightMap_add_right
   rightMap_sub_left rightMap_sub_right rightMap_scale_left rightMap_scale_right
   matAdd_congr matSub_congr matScale_congr matScale_mul matScale_one matScale_add matScale_sub
   matAdd_comm matAdd_assoc subst_matAdd subst_matSub subst_matScale subst_matId
   subst_canonicalCells subst_canonicalRow)
open SpreadCodedShellBounds
  (kron_canonical integerCells_congr_dim tower_lattice_inverse_pair_exact)
open SpreadCodedSplitNeighborDeterminant (coded_isometry_symm)
open SpreadCodedTowerBoxes
  (coded_isometry_explicit_left_inverse tower_lattice_automorphism_const_bound)
open SpreadCodedTowerHenselSeed
  (generalLattice generalLatticeInv towerLatticeInv
   qmul_naturalPoint_ofGaussian_oneCode self_adjoint_block self_adjoint_kron
   rightMap_same_matrixProduct)
open SpreadMatrixTrace
  (same row subst_same subst_row read flip chain pre post assoc reverse_product)
open SpreadNeighborOrdinaryBlock (lt_two_cases block block00 block01 block10 block11 subst_block)
open SpreadNeighborOrdinaryConductor (bases exponents bases_guard conductor tower_conductor)
open SpreadNeighborTraceForm (pull subst_pull compose)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem l02 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
private theorem l12 : Γ ⊢[PRAAx] lt (one : PTm n) two := by ipra_le!

private theorem ne01 : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) :=
  .impI (lt_irrefl zero _ (lt_congr (.eqRefl zero) Prf.hyp0.eqSymm (le_refl one)))

private theorem ne10 : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ zero) :=
  .impI (lt_irrefl zero _ (lt_congr (.eqRefl zero) Prf.hyp0 (le_refl one)))

private theorem qnegative_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] qnegative a ≐ qnegative b := by
  ipra_congr (qnegative (var 0) : PTm 1) with [h] using [subst_qnegative]

private theorem qmul_one_left {a : PTm n} (ha : Γ ⊢[PRAAx] canonical a) :
    Γ ⊢[PRAAx] qmul qone a ≐ a :=
  (qmul_commutative qone a).eqTrans (qmul_one_right a ha)

private theorem qadd_zero_left {a : PTm n} (ha : Γ ⊢[PRAAx] canonical a) :
    Γ ⊢[PRAAx] qadd qzero a ≐ a :=
  (by ipra_gauss_eq : Γ ⊢[PRAAx] qadd qzero a ≐ qadd a qzero).eqTrans (qadd_zero_right a ha)

private theorem qmul_neg_one_left {a : PTm n} (ha : Γ ⊢[PRAAx] canonical a) :
    Γ ⊢[PRAAx] qmul (qnegative qone) a ≐ qnegative a :=
  (by ipra_gauss_eq : Γ ⊢[PRAAx] qmul (qnegative qone) a ≐ qnegative (qmul qone a)).eqTrans
    (qnegative_congr (qmul_one_left ha))

private theorem canonicalCells_of_integerCells {A m : PTm n}
    (h : Γ ⊢[PRAAx] integerCells A m) :
    Γ ⊢[PRAAx] canonicalCells A m m := by
  unfold canonicalCells SpreadCodedMatrixAlgebra.canonicalRow
  ipra_enter [hi, hj] with [h] using [subst_integerCells, subst_cell]
  have hc := integerCells_at h hi hj
  exact canonical_congr hc.andE₂ (embed_canonical _)

private theorem canonicalCells_congr_dim {A M1 M2 N1 N2 : PTm n}
    (hM : Γ ⊢[PRAAx] M1 ≐ M2) (hN : Γ ⊢[PRAAx] N1 ≐ N2)
    (h : Γ ⊢[PRAAx] canonicalCells A M1 N1) :
    Γ ⊢[PRAAx] canonicalCells A M2 N2 := by
  unfold canonicalCells SpreadCodedMatrixAlgebra.canonicalRow
  ipra_enter [hi, hj] with [hM, hN, h] using [subst_canonicalCells, subst_cell]
  exact canonical_at h (lt_congr (.eqRefl _) hM.eqSymm hi) (lt_congr (.eqRefl _) hN.eqSymm hj)

private theorem integerCells_congr_same {A B m : PTm n}
    (hSame : Γ ⊢[PRAAx] same A B m m) (hB : Γ ⊢[PRAAx] integerCells B m) :
    Γ ⊢[PRAAx] integerCells A m := by
  unfold integerCells SpreadCodedKroneckerDeterminant.integerRow
  ipra_enter [hi, hj] with [hSame, hB] using [subst_same, subst_integerCells, subst_cell]
  exact isIntCell_congr (read hSame hi hj).eqSymm (integerCells_at hB hi hj)

private theorem integerCells_matAdd {A B m : PTm n}
    (hA : Γ ⊢[PRAAx] integerCells A m) (hB : Γ ⊢[PRAAx] integerCells B m) :
    Γ ⊢[PRAAx] integerCells (matAdd A B m m) m := by
  unfold integerCells SpreadCodedKroneckerDeterminant.integerRow
  ipra_enter [hi, hj] with [hA, hB] using [subst_integerCells, subst_matAdd, subst_cell]
  exact isIntCell_congr (matAdd_at _ _ _ _ _ _ hi hj).eqSymm
    (isIntCell_qadd (integerCells_at hA hi hj) (integerCells_at hB hi hj))

private theorem same_of_eq {A B M N : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] same A B M N := by
  unfold same row
  ipra_enter [hi, hj] with [h] using [subst_cell]
  exact cell_congr h (.eqRefl _) (.eqRefl _)

private theorem delta_symm (i j : PTm n) :
    Γ ⊢[PRAAx] delta i j ≐ delta j i := by
  refine .orE (eq_or_ne i j) ?_ ?_
  · exact (delta_equal i j Prf.hyp0).eqTrans (delta_equal j i Prf.hyp0.eqSymm).eqSymm
  · exact (delta_unequal i j Prf.hyp0).eqTrans
      (delta_unequal j i (.impI (.impE Prf.hyp1 Prf.hyp0.eqSymm))).eqSymm

private theorem cellc (A : PTm n) {i j a b : PTm n} (hi : Γ ⊢[PRAAx] i ≐ a)
    (hj : Γ ⊢[PRAAx] j ≐ b) : Γ ⊢[PRAAx] cell A i j ≐ cell A a b :=
  cell_congr (.eqRefl A) hi hj

private theorem same_of_cells2 {A B : PTm n}
    (h00 : Γ ⊢[PRAAx] cell A zero zero ≐ cell B zero zero)
    (h01 : Γ ⊢[PRAAx] cell A zero one ≐ cell B zero one)
    (h10 : Γ ⊢[PRAAx] cell A one zero ≐ cell B one zero)
    (h11 : Γ ⊢[PRAAx] cell A one one ≐ cell B one one) :
    Γ ⊢[PRAAx] same A B two two := by
  unfold same row
  ipra_enter [hi, hj] with [h00, h01, h10, h11] using [subst_cell]
  ipra_rcases lt_two_cases hi as iz | io with [hj, h00, h01, h10, h11]
  · ipra_rcases lt_two_cases hj as jz | jo with [iz, h00, h01, h10, h11]
    · exact (cellc _ iz jz).eqTrans (h00.eqTrans (cellc _ iz.eqSymm jz.eqSymm))
    · exact (cellc _ iz jo).eqTrans (h01.eqTrans (cellc _ iz.eqSymm jo.eqSymm))
  · ipra_rcases lt_two_cases hj as jz | jo with [io, h00, h01, h10, h11]
    · exact (cellc _ io jz).eqTrans (h10.eqTrans (cellc _ io.eqSymm jz.eqSymm))
    · exact (cellc _ io jo).eqTrans (h11.eqTrans (cellc _ io.eqSymm jo.eqSymm))

private theorem prod_cell2 (A B a b : PTm n) (ha : Γ ⊢[PRAAx] lt a two) (hb : Γ ⊢[PRAAx] lt b two) :
    Γ ⊢[PRAAx] cell (rightMap A B two two two) a b ≐
      qadd (qadd qzero (qmul (cell A a zero) (cell B zero b))) (qmul (cell A a one) (cell B one b)) := by
  have h1 := right_map_cell A B two two two a b ha hb
  have h2 := GaussianRationalFiniteSum.sum_succ (Γ := Γ) scalarBody zero (scalarData A B a b)
  have h0 := qadd_congr (GaussianRationalFiniteSum.sum_zero (Γ := Γ) scalarBody (scalarData A B a b))
    (scalar_body_at A B a b zero)
  exact h1.eqTrans ((GaussianRationalFiniteSum.sum_succ (Γ := Γ) scalarBody one (scalarData A B a b)).eqTrans
    (qadd_congr (h2.eqTrans h0) (scalar_body_at A B a b one)))

private theorem mul_zero_add (W x : PTm n) : Γ ⊢[PRAAx] W * zero + x ≐ x := by ipra_ring
private theorem mul_one_add (W x : PTm n) : Γ ⊢[PRAAx] W * one + x ≐ W + x := by ipra_ring

private theorem lt_two_mul_left {i W : PTm n} (hi : Γ ⊢[PRAAx] lt i W) :
    Γ ⊢[PRAAx] lt i (two * W) :=
  lt_of_lt_of_le hi
    (le_congr (.eqRefl W) (by ipra_ring : Γ ⊢[PRAAx] W + W ≐ two * W) (le_add_right W W))

private theorem lt_two_mul_right {i W : PTm n} (hi : Γ ⊢[PRAAx] lt i W) :
    Γ ⊢[PRAAx] lt (W + i) (two * W) := by
  let r := monus W (succ i)
  have hSum : Γ ⊢[PRAAx] two * W ≐ succ (W + i) + r :=
    (by ipra_ring : Γ ⊢[PRAAx] two * W ≐ W + W).eqTrans
      ((congrAdd (.eqRefl W) (eq_add_of_le hi)).eqTrans
        ((congrAdd (.eqRefl W) (congrAdd (succ_eq_add_one i) (.eqRefl r))).eqTrans
          ((by ipra_ring : Γ ⊢[PRAAx] W + ((i + one) + r) ≐ ((W + i) + one) + r).eqTrans
            (congrAdd (succ_eq_add_one (W + i)).eqSymm (.eqRefl r)))))
  exact le_of_eq_add hSum

private theorem lt_factor_right {r m1 m2 : PTm n} (hr : Γ ⊢[PRAAx] lt r (m1 * m2)) :
    Γ ⊢[PRAAx] m2 ≐ succ (pred m2) := by
  refine .orE (zero_or_succ m2) ?_ Prf.hyp0
  have hm0 : (m2 ≐ zero) :: Γ ⊢[PRAAx] lt r zero :=
    lt_congr (.eqRefl r) ((congrMul (.eqRefl m1) Prf.hyp0).eqTrans (mul_zero m1)) hr.wk
  exact .botE _ (lt_irrefl _ _ (lt_of_le_of_lt (zero_le r) hm0))

private theorem lt_factor_two_right {r W : PTm n} (hr : Γ ⊢[PRAAx] lt r (two * W)) :
    Γ ⊢[PRAAx] le one W := by
  have hm2 := lt_factor_right hr
  exact le_congr (.eqRefl one) hm2.eqSymm (Common.one_le_succ (pred W))

private theorem quo_lt_two {r W : PTm n} (hW : Γ ⊢[PRAAx] le one W)
    (hr : Γ ⊢[PRAAx] lt r (two * W)) :
    Γ ⊢[PRAAx] lt (quo r W) two :=
  Division.quo_lt_of_lt_mul (Common.pos_of_one_le hW) (lt_congr (.eqRefl r) (mul_comm two W) hr)

private theorem subst_up_shift_local {m n : Nat} (σ : Fin m → PTm n) (x : PTm m) :
    Syn.subst (Syn.up σ) (Syn.shift x) = Syn.shift (Syn.subst σ x) := by
  rw [Syn.subst_shift, Syn.shift_subst]
  simp

def blockEq00 (A B W : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift W) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift W)) ⟶
      cell (Syn.shift (Syn.shift A)) (var 1) (var 0) ≐
        cell (Syn.shift (Syn.shift B)) (var 1) (var 0)))

ipra_subst blockEq00 [subst_up_shift_local, subst_cell]

def blockEq01 (A B W : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift W) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift W)) ⟶
      cell (Syn.shift (Syn.shift A)) (var 1) (Syn.shift (Syn.shift W) + var 0) ≐
        cell (Syn.shift (Syn.shift B)) (var 1) (Syn.shift (Syn.shift W) + var 0)))

ipra_subst blockEq01 [subst_up_shift_local, subst_cell, PTm.subst_add]

def blockEq10 (A B W : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift W) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift W)) ⟶
      cell (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift W) + var 1) (var 0) ≐
        cell (Syn.shift (Syn.shift B)) (Syn.shift (Syn.shift W) + var 1) (var 0)))

ipra_subst blockEq10 [subst_up_shift_local, subst_cell, PTm.subst_add]

def blockEq11 (A B W : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift W) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift W)) ⟶
      cell (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift W) + var 1) (Syn.shift (Syn.shift W) + var 0) ≐
        cell (Syn.shift (Syn.shift B)) (Syn.shift (Syn.shift W) + var 1) (Syn.shift (Syn.shift W) + var 0)))

ipra_subst blockEq11 [subst_up_shift_local, subst_cell, PTm.subst_add]

private theorem same_two_blocks_00 {A B W i j : PTm n}
    (h : Γ ⊢[PRAAx] blockEq00 A B W)
    (hi : Γ ⊢[PRAAx] lt i W) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] cell A i j ≐ cell B i j := by
  unfold blockEq00 at h
  have h1 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift W) ⟶
      cell (Syn.shift A) (Syn.shift i) (var 0) ≐ cell (Syn.shift B) (Syn.shift i) (var 0)) := by
    ipra_elim h at i with [hi] using [subst_up_shift_local, subst_cell]
  ipra_elim h1 at j with [hj] using [subst_cell]

private theorem same_two_blocks_01 {A B W i j : PTm n}
    (h : Γ ⊢[PRAAx] blockEq01 A B W)
    (hi : Γ ⊢[PRAAx] lt i W) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] cell A i (W + j) ≐ cell B i (W + j) := by
  unfold blockEq01 at h
  have h1 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift W) ⟶
      cell (Syn.shift A) (Syn.shift i) (Syn.shift W + var 0) ≐
        cell (Syn.shift B) (Syn.shift i) (Syn.shift W + var 0)) := by
    ipra_elim h at i with [hi] using [subst_up_shift_local, subst_cell, PTm.subst_add]
  ipra_elim h1 at j with [hj] using [subst_cell, PTm.subst_add]

private theorem same_two_blocks_10 {A B W i j : PTm n}
    (h : Γ ⊢[PRAAx] blockEq10 A B W)
    (hi : Γ ⊢[PRAAx] lt i W) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] cell A (W + i) j ≐ cell B (W + i) j := by
  unfold blockEq10 at h
  have h1 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift W) ⟶
      cell (Syn.shift A) (Syn.shift W + Syn.shift i) (var 0) ≐
        cell (Syn.shift B) (Syn.shift W + Syn.shift i) (var 0)) := by
    ipra_elim h at i with [hi] using [subst_up_shift_local, subst_cell, PTm.subst_add]
  ipra_elim h1 at j with [hj] using [subst_cell, PTm.subst_add]

private theorem same_two_blocks_11 {A B W i j : PTm n}
    (h : Γ ⊢[PRAAx] blockEq11 A B W)
    (hi : Γ ⊢[PRAAx] lt i W) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] cell A (W + i) (W + j) ≐ cell B (W + i) (W + j) := by
  unfold blockEq11 at h
  have h1 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift W) ⟶
      cell (Syn.shift A) (Syn.shift W + Syn.shift i) (Syn.shift W + var 0) ≐
        cell (Syn.shift B) (Syn.shift W + Syn.shift i) (Syn.shift W + var 0)) := by
    ipra_elim h at i with [hi] using [subst_up_shift_local, subst_cell, PTm.subst_add]
  ipra_elim h1 at j with [hj] using [subst_cell, PTm.subst_add]

private theorem same_two_blocks {A B W : PTm n}
    (h00 : Γ ⊢[PRAAx] blockEq00 A B W)
    (h01 : Γ ⊢[PRAAx] blockEq01 A B W)
    (h10 : Γ ⊢[PRAAx] blockEq10 A B W)
    (h11 : Γ ⊢[PRAAx] blockEq11 A B W) :
    Γ ⊢[PRAAx] same A B (two * W) (two * W) := by
  unfold same row
  ipra_enter [hr, hc] with [h00, h01, h10, h11] using
    [subst_blockEq00, subst_blockEq01, subst_blockEq10, subst_blockEq11, subst_cell, PTm.subst_mul]
  let A' := Syn.shift (Syn.shift A)
  let B' := Syn.shift (Syn.shift B)
  let W' := Syn.shift (Syn.shift W)
  have hW := lt_factor_two_right hr
  have hWPos := Common.pos_of_one_le hW
  have hdr := div_mod_at (x := var 1) hWPos
  have hdc := div_mod_at (x := var 0) hWPos
  have hqr := quo_lt_two hW hr
  have hqc := quo_lt_two hW hc
  ipra_rcases lt_two_cases hqr as r0 | r1 with [hdr, hdc, hqc, h00, h01, h10, h11]
  · have hrEq := hdr.andE₁.eqTrans ((congrAdd (congrMul (.eqRefl _) r0) (.eqRefl _)).eqTrans
      (mul_zero_add W' (rem (var 1) W')))
    ipra_rcases lt_two_cases hqc as c0 | c1 with [hrEq, hdr, hdc, h00, h01]
    · have hcEq := hdc.andE₁.eqTrans ((congrAdd (congrMul (.eqRefl _) c0) (.eqRefl _)).eqTrans
        (mul_zero_add W' (rem (var 0) W')))
      exact (cellc A' hrEq hcEq).eqTrans ((same_two_blocks_00 h00 hdr.andE₂ hdc.andE₂).eqTrans (cellc B' hrEq.eqSymm hcEq.eqSymm))
    · have hcEq := hdc.andE₁.eqTrans ((congrAdd (congrMul (.eqRefl _) c1) (.eqRefl _)).eqTrans
        (mul_one_add W' (rem (var 0) W')))
      exact (cellc A' hrEq hcEq).eqTrans ((same_two_blocks_01 h01 hdr.andE₂ hdc.andE₂).eqTrans (cellc B' hrEq.eqSymm hcEq.eqSymm))
  · have hrEq := hdr.andE₁.eqTrans ((congrAdd (congrMul (.eqRefl _) r1) (.eqRefl _)).eqTrans
      (mul_one_add W' (rem (var 1) W')))
    ipra_rcases lt_two_cases hqc as c0 | c1 with [hrEq, hdr, hdc, h10, h11]
    · have hcEq := hdc.andE₁.eqTrans ((congrAdd (congrMul (.eqRefl _) c0) (.eqRefl _)).eqTrans
        (mul_zero_add W' (rem (var 0) W')))
      exact (cellc A' hrEq hcEq).eqTrans ((same_two_blocks_10 h10 hdr.andE₂ hdc.andE₂).eqTrans (cellc B' hrEq.eqSymm hcEq.eqSymm))
    · have hcEq := hdc.andE₁.eqTrans ((congrAdd (congrMul (.eqRefl _) c1) (.eqRefl _)).eqTrans
        (mul_one_add W' (rem (var 0) W')))
      exact (cellc A' hrEq hcEq).eqTrans ((same_two_blocks_11 h11 hdr.andE₂ hdc.andE₂).eqTrans (cellc B' hrEq.eqSymm hcEq.eqSymm))

/-! ## Section 1: Unconditional Two-Sided Inverses & General Two-Form Commutation -/

section TwoSidedInverses

private theorem rightMap_transpose_id {L U N : PTm n}
    (hLU : Γ ⊢[PRAAx] same (rightMap L U N N N) (matId N) N N) :
    Γ ⊢[PRAAx] identityCells (rightMap (transpose U N N) (transpose L N N) N N N) N := by
  unfold identityCells identityRow
  ipra_enter [hi, hj] with [hLU] using [subst_cell, subst_rightMap, subst_transpose, subst_same, subst_matId]
  let L' := Syn.shift (Syn.shift L)
  let U' := Syn.shift (Syn.shift U)
  let N' := Syn.shift (Syn.shift N)
  refine (recode_congr ?_).eqTrans (recode_eq _ (delta_canonical (var 1) (var 0)))
  refine (right_map_cell (transpose U' N' N') (transpose L' N' N') N' N' N' (var 1) (var 0) hi hj).eqTrans ?_
  refine Prf.eqTrans ?_ ((right_map_cell L' U' N' N' N' (var 0) (var 1) hj hi).eqSymm.eqTrans
    ((read hLU hj hi).eqTrans ((matId_at N' (var 0) (var 1) hj hi).eqTrans (delta_symm (var 0) (var 1)))))
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hi, hj] using [subst_scalarData, subst_transpose]
  have eU := transpose_lookup (Syn.shift U') (Syn.shift N') (Syn.shift N') (var 2) (var 0) hi hk
  have eL := transpose_lookup (Syn.shift L') (Syn.shift N') (Syn.shift N') (var 0) (var 1) hk hj
  exact (scalar_body_at _ _ _ _ (var 0)).eqTrans
    (((qmul_congr eU eL).eqTrans (qmul_commutative _ _)).eqTrans
      (scalar_body_at _ _ _ _ (var 0)).eqSymm)

theorem left_inverse_is_right_inverse {L U N : PTm n}
    (hU : Γ ⊢[PRAAx] canonicalCells U N N)
    (hL : Γ ⊢[PRAAx] canonicalCells L N N)
    (hLU : Γ ⊢[PRAAx] same (rightMap L U N N N) (matId N) N N) :
    Γ ⊢[PRAAx] same (rightMap U L N N N) (matId N) N N := by
  have hId := rightMap_transpose_id hLU
  have hRkProd := identity_rank (rightMap (transpose U N N) (transpose L N N) N N N) N
    (right_map_shape _ _ _ _ _) hId
  have hRkT : Γ ⊢[PRAAx] rank (transpose U N N) N N ≐ N :=
    le_antisymm (rank_bound (transpose U N N) N N)
      (le_congr hRkProd (.eqRefl (rank (transpose U N N) N N))
        (rank_right_map_le _ _ _ _ _ (transpose_shape U N N)))
  let R := inverse U N N
  let R' := rightMap (matId N) R N N N
  have hUR : Γ ⊢[PRAAx] same (rightMap U (inverse U N N) N N N) (matId N) N N := by
    unfold same row
    ipra_enter [hi, hj] with [hRkT] using
      [subst_cell, subst_rightMap, subst_matId, GaussianRationalFullRowInverse.subst_inverse]
    exact (inverse_cell (Syn.shift (Syn.shift U)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift N))
      (var 1) (var 0) hRkT hi hj).eqTrans (matId_at _ _ _ hi hj).eqSymm
  have hUR' : Γ ⊢[PRAAx] same (rightMap U R' N N N) (matId N) N N :=
    chain (flip (assoc U (matId N) R N N N N)) (chain (post R N (rightMap_id_right U N N hU)) hUR)
  have hLR' : Γ ⊢[PRAAx] same L R' N N :=
    chain (flip (rightMap_id_right L N N hL))
      (chain (pre L N (flip hUR'))
        (chain (flip (assoc L U R' N N N N))
          (chain (post R' N hLU) (rightMap_id_left R' N N (rightMap_canonical _ _ _ _ _)))))
  exact chain (pre U N hLR') hUR'

theorem coded_isometry_two_sided_inverse {G' G A F d N : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] canonicalCells F N N)
    (hIso : Γ ⊢[PRAAx] same (pull G' F N) G N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    let F_L := matScale (ofGaussian oneCode d)
      (rightMap (rightMap A (adjoint F N N) N N N) G' N N N) N N
    Γ ⊢[PRAAx]
      same (rightMap F_L F N N N) (matId N) N N ⋏
      same (rightMap F F_L N N N) (matId N) N N := by
  intro F_L
  have hLeft := coded_isometry_explicit_left_inverse hd hIso hAG
  have hRight := left_inverse_is_right_inverse hF
    (matScale_canonical (ofGaussian oneCode d) (rightMap (rightMap A (adjoint F N N) N N N) G' N N N) N N)
    hLeft
  exact .andI hLeft hRight

theorem coded_isometry_reverse {G' G A F d N : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hG' : Γ ⊢[PRAAx] canonicalCells G' N N)
    (hF : Γ ⊢[PRAAx] canonicalCells F N N)
    (hIso : Γ ⊢[PRAAx] same (pull G' F N) G N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    let F_L := matScale (ofGaussian oneCode d)
      (rightMap (rightMap A (adjoint F N N) N N N) G' N N N) N N
    Γ ⊢[PRAAx] same (pull G F_L N) G' N N := by
  intro F_L
  exact coded_isometry_symm G' G F F_L N hG' hIso
    (coded_isometry_two_sided_inverse hd hF hIso hAG).andE₂

theorem coded_commute_of_two_forms_general {G' G A U Ω d N : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hU : Γ ⊢[PRAAx] canonicalCells U N N)
    (hΩ : Γ ⊢[PRAAx] canonicalCells Ω N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hIso : Γ ⊢[PRAAx] same (pull G' U N) G N N)
    (hIsoΩ : Γ ⊢[PRAAx] same (pull (rightMap G' Ω N N N) U N) (rightMap G Ω N N N) N N) :
    Γ ⊢[PRAAx] same (rightMap U Ω N N N) (rightMap Ω U N N N) N N := by
  let invD := ofGaussian oneCode d
  let M := rightMap A (adjoint U N N) N N N
  let F_L := matScale invD (rightMap M G' N N N) N N
  have hUL := (coded_isometry_two_sided_inverse hd hU hIso hAG).andE₂
  have p1 : Γ ⊢[PRAAx] same (rightMap F_L (rightMap Ω U N N N) N N N)
      (matScale invD (rightMap (rightMap M G' N N N) (rightMap Ω U N N N) N N N) N N) N N :=
    rightMap_scale_left invD (rightMap M G' N N N) (rightMap Ω U N N N) N N N
  have p2 : Γ ⊢[PRAAx] same (rightMap (rightMap M G' N N N) (rightMap Ω U N N N) N N N)
      (rightMap A (pull (rightMap G' Ω N N N) U N) N N N) N N := by
    have a1 := assoc (Γ := Γ) M G' (rightMap Ω U N N N) N N N N
    have a2 := pre (Γ := Γ) M N (flip (assoc (Γ := Γ) G' Ω U N N N N))
    have a3 := assoc (Γ := Γ) A (adjoint U N N) (rightMap (rightMap G' Ω N N N) U N N N) N N N N
    exact chain a1 (chain a2 a3)
  have p3 := chain p2 (pre A N hIsoΩ)
  have hAGΩ : Γ ⊢[PRAAx] same (rightMap A (rightMap G Ω N N N) N N N)
      (matScale (naturalPoint d) Ω N N) N N :=
    chain (flip (assoc A G Ω N N N N))
      (chain (post Ω N hAG)
        (chain (rightMap_scale_left (naturalPoint d) (matId N) Ω N N N)
          (matScale_congr (.eqRefl _) (rightMap_id_left Ω N N hΩ))))
  have p5 := matScale_mul (Γ := Γ) invD (naturalPoint d) Ω N N
  have hMul : Γ ⊢[PRAAx] qmul invD (naturalPoint d) ≐ qone :=
    (qmul_commutative invD (naturalPoint d)).eqTrans (qmul_naturalPoint_ofGaussian_oneCode hd)
  have p6 := chain (matScale_congr hMul (same_refl Ω N N)) (matScale_one Ω N N hΩ)
  have hLeftΩ : Γ ⊢[PRAAx] same (rightMap F_L (rightMap Ω U N N N) N N N) Ω N N :=
    chain p1 (chain (matScale_congr (.eqRefl invD) (chain p3 hAGΩ)) (chain p5 p6))
  exact chain (flip (pre U N hLeftΩ))
    (chain (flip (assoc U F_L (rightMap Ω U N N N) N N N N))
      (chain (post (rightMap Ω U N N N) N hUL)
        (rightMap_id_left _ N N (rightMap_canonical _ _ _ _ _))))

theorem tower_isometry_two_sided_inverse (s e G' F : PTm n)
    (hF : Γ ⊢[PRAAx] canonicalCells F
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIso : Γ ⊢[PRAAx] same
      (pull G' F (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
      (towerLattice s e)
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let N := two * phi q
    let d := num 9239 * q
    let A := towerLatticeInv s e
    let F_L := matScale (ofGaussian oneCode d)
      (rightMap (rightMap A (adjoint F N N) N N N) G' N N N) N N
    Γ ⊢[PRAAx] same (rightMap F_L F N N N) (matId N) N N ⋏ same (rightMap F F_L N N N) (matId N) N N := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact coded_isometry_two_sided_inverse hEx.andE₁ hF hIso hEx.andE₂.andE₂.andE₂.andE₂.andE₂

theorem tower_isometry_reverse (s e G' F : PTm n)
    (hG' : Γ ⊢[PRAAx] canonicalCells G'
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hF : Γ ⊢[PRAAx] canonicalCells F
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIso : Γ ⊢[PRAAx] same
      (pull G' F (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
      (towerLattice s e)
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let N := two * phi q
    let d := num 9239 * q
    let A := towerLatticeInv s e
    let F_L := matScale (ofGaussian oneCode d)
      (rightMap (rightMap A (adjoint F N N) N N N) G' N N N) N N
    Γ ⊢[PRAAx] same (pull (towerLattice s e) F_L N) G' N N := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact coded_isometry_reverse hEx.andE₁ hG' hF hIso hEx.andE₂.andE₂.andE₂.andE₂.andE₂

theorem tower_commute_of_two_forms (s e G' U Ω : PTm n)
    (hU : Γ ⊢[PRAAx] canonicalCells U
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hΩ : Γ ⊢[PRAAx] canonicalCells Ω
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIso : Γ ⊢[PRAAx] same
      (pull G' U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
      (towerLattice s e)
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIsoΩ : Γ ⊢[PRAAx] same
      (pull (rightMap G' Ω
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
      (rightMap (towerLattice s e) Ω
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let N := two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))
    Γ ⊢[PRAAx] same (rightMap U Ω N N N) (rightMap Ω U N N N) N N := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact coded_commute_of_two_forms_general hEx.andE₁ hU hΩ
    hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hIso hIsoΩ

end TwoSidedInverses

/-! ## Section 2: Coded CM Order `𝒪_K = ℤ[β]` (`β² - β + 2310 = 0`) & Kronecker Algebra -/

section CodedCMOrder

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
  unfold integerCells SpreadCodedKroneckerDeterminant.integerRow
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

theorem kron_same_of_same {A1 A2 B1 B2 m1 m2 : PTm n}
    (hA : Γ ⊢[PRAAx] same A1 A2 m1 m1) (hB : Γ ⊢[PRAAx] same B1 B2 m2 m2) :
    Γ ⊢[PRAAx] same (kron A1 B1 m1 m1 m2 m2) (kron A2 B2 m1 m1 m2 m2) (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hr, hc] with [hA, hB] using [subst_same, subst_kron, PTm.subst_mul]
  have hm2Pos := lt_factor_right hr
  have hqi := Division.quo_lt_of_lt_mul hm2Pos (lt_congr (.eqRefl _) (mul_comm _ _) hr)
  have hqj := Division.quo_lt_of_lt_mul hm2Pos (lt_congr (.eqRefl _) (mul_comm _ _) hc)
  have hri := (div_mod_at (x := var 1) hm2Pos).andE₂
  have hrj := (div_mod_at (x := var 0) hm2Pos).andE₂
  exact (isKron_at (kron_isKron _ _ _ _ _ _) hr hc).eqTrans
    ((qmul_congr (read hA hqi hqj) (read hB hri hrj)).eqTrans
      (isKron_at (kron_isKron _ _ _ _ _ _) hr hc).eqSymm)

theorem kron_matId (m1 m2 : PTm n) :
    Γ ⊢[PRAAx] same (kron (matId m1) (matId m2) m1 m1 m2 m2) (matId (m1 * m2)) (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hi, hj] using [subst_kron, subst_matId, PTm.subst_mul]
  let m2' := Syn.shift (Syn.shift m2)
  have hm2Pos := lt_factor_right hi
  have hdi := div_mod_at (x := var 1) hm2Pos
  have hdj := div_mod_at (x := var 0) hm2Pos
  have hqi := Division.quo_lt_of_lt_mul hm2Pos (lt_congr (.eqRefl _) (mul_comm _ _) hi)
  have hqj := Division.quo_lt_of_lt_mul hm2Pos (lt_congr (.eqRefl _) (mul_comm _ _) hj)
  have hK := (isKron_at (kron_isKron _ _ _ _ _ _) hi hj).eqTrans
    (qmul_congr (matId_at _ _ _ hqi hqj) (matId_at _ _ _ hdi.andE₂ hdj.andE₂))
  refine hK.eqTrans (Prf.eqTrans ?_ (matId_at _ _ _ hi hj).eqSymm)
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · exact (qmul_congr
        (delta_equal _ _ (congrAp2 quoF Prf.hyp0 (.eqRefl m2')))
        (delta_equal _ _ (congrAp2 remF Prf.hyp0 (.eqRefl m2')))).eqTrans
      ((qmul_one_right qone qone_canonical).eqTrans (delta_equal _ _ Prf.hyp0).eqSymm)
  · refine Prf.eqTrans ?_ (delta_unequal _ _ Prf.hyp0).eqSymm
    refine .orE (eq_or_ne (quo (var 1) m2') (quo (var 0) m2')) ?_ ?_
    · refine (qmul_congr (.eqRefl _) (delta_unequal _ _ (.impI ?_))).eqTrans (qmul_zero_right _)
      exact .impE Prf.hyp2
        (hdi.andE₁.wk.wk.wk.eqTrans
          ((congrAdd (congrMul (.eqRefl m2') Prf.hyp1) Prf.hyp0).eqTrans hdj.andE₁.wk.wk.wk.eqSymm))
    · exact (qmul_congr (delta_unequal _ _ Prf.hyp0) (.eqRefl _)).eqTrans (qmul_zero_left _)

theorem rightMap_kron (A1 A2 B1 B2 m1 m2 : PTm n) :
    Γ ⊢[PRAAx]
      same (rightMap (kron A1 A2 m1 m1 m2 m2) (kron B1 B2 m1 m1 m2 m2) (m1 * m2) (m1 * m2) (m1 * m2))
        (kron (rightMap A1 B1 m1 m1 m1) (rightMap A2 B2 m2 m2 m2) m1 m1 m2 m2) (m1 * m2) (m1 * m2) := by
  have h1 := rightMap_same_matrixProduct (Γ := Γ) (kron A1 A2 m1 m1 m2 m2) (kron B1 B2 m1 m1 m2 m2) (m1 * m2)
  have hKron := SpreadCodedKroneckerDeterminant.matrixProduct_of_isKron
    (kron_isKron (Γ := Γ) A1 A2 m1 m1 m2 m2) (kron_isKron (Γ := Γ) B1 B2 m1 m1 m2 m2)
  have h2 : Γ ⊢[PRAAx]
      same (matrixProduct (kron A1 A2 m1 m1 m2 m2) (kron B1 B2 m1 m1 m2 m2) (m1 * m2))
        (kron (matrixProduct A1 B1 m1) (matrixProduct A2 B2 m2) m1 m1 m2 m2) (m1 * m2) (m1 * m2) := by
    unfold same row
    ipra_enter [hr, hc] with [hKron] using [subst_cell, subst_kron, PTm.subst_mul,
      SpreadCodedKroneckerDeterminant.subst_isKron, GaussianRationalMatrixFiniteSums.subst_matrixProduct]
    exact (isKron_at hKron hr hc).eqTrans (isKron_at (kron_isKron _ _ _ _ _ _) hr hc).eqSymm
  have h3 := kron_same_of_same
    (flip (rightMap_same_matrixProduct (Γ := Γ) A1 B1 m1))
    (flip (rightMap_same_matrixProduct (Γ := Γ) A2 B2 m2))
  exact chain h1 (chain h2 h3)

theorem adjoint_kron (A B m1 m2 : PTm n) :
    Γ ⊢[PRAAx]
      same (adjoint (kron A B m1 m1 m2 m2) (m1 * m2) (m1 * m2))
        (kron (adjoint A m1 m1) (adjoint B m2 m2) m1 m1 m2 m2) (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hr, hc] using [subst_adjoint, subst_kron, PTm.subst_mul]
  have hm2Pos := lt_factor_right hr
  have hqr := Division.quo_lt_of_lt_mul hm2Pos (lt_congr (.eqRefl _) (mul_comm _ _) hr)
  have hqc := Division.quo_lt_of_lt_mul hm2Pos (lt_congr (.eqRefl _) (mul_comm _ _) hc)
  have hrr := (div_mod_at (x := var 1) hm2Pos).andE₂
  have hrc := (div_mod_at (x := var 0) hm2Pos).andE₂
  exact ((adjoint_at _ _ _ (var 0) (var 1) hc hr).eqTrans
      ((point_congr (isKron_at (kron_isKron _ _ _ _ _ _) hc hr)).eqTrans (point_mul _ _))).eqTrans
    ((qmul_congr
        (adjoint_at _ _ _ (quo (var 0) _) (quo (var 1) _) hqc hqr).eqSymm
        (adjoint_at _ _ _ (rem (var 0) _) (rem (var 1) _) hrc hrr).eqSymm).eqTrans
      (isKron_at (kron_isKron _ _ _ _ _ _) hr hc).eqSymm)

theorem matAdd_kron_left (A1 A2 B m1 m2 : PTm n) :
    Γ ⊢[PRAAx]
      same (matAdd (kron A1 B m1 m1 m2 m2) (kron A2 B m1 m1 m2 m2) (m1 * m2) (m1 * m2))
        (kron (matAdd A1 A2 m1 m1) B m1 m1 m2 m2) (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hr, hc] using [subst_matAdd, subst_kron, PTm.subst_mul]
  have hm2Pos := lt_factor_right hr
  have hqr := Division.quo_lt_of_lt_mul hm2Pos (lt_congr (.eqRefl _) (mul_comm _ _) hr)
  have hqc := Division.quo_lt_of_lt_mul hm2Pos (lt_congr (.eqRefl _) (mul_comm _ _) hc)
  refine ((matAdd_at _ _ _ _ _ _ hr hc).eqTrans
      (qadd_congr (isKron_at (kron_isKron _ _ _ _ _ _) hr hc)
        (isKron_at (kron_isKron _ _ _ _ _ _) hr hc))).eqTrans
    (Prf.eqTrans ?_ ((isKron_at (kron_isKron _ _ _ _ _ _) hr hc).eqTrans
      (qmul_congr (matAdd_at _ _ _ _ _ _ hqr hqc) (.eqRefl _))).eqSymm)
  ipra_gauss_eq

theorem matAdd_kron_right (A B1 B2 m1 m2 : PTm n) :
    Γ ⊢[PRAAx]
      same (matAdd (kron A B1 m1 m1 m2 m2) (kron A B2 m1 m1 m2 m2) (m1 * m2) (m1 * m2))
        (kron A (matAdd B1 B2 m2 m2) m1 m1 m2 m2) (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hr, hc] using [subst_matAdd, subst_kron, PTm.subst_mul]
  have hm2Pos := lt_factor_right hr
  have hrr := (div_mod_at (x := var 1) hm2Pos).andE₂
  have hrc := (div_mod_at (x := var 0) hm2Pos).andE₂
  refine ((matAdd_at _ _ _ _ _ _ hr hc).eqTrans
      (qadd_congr (isKron_at (kron_isKron _ _ _ _ _ _) hr hc)
        (isKron_at (kron_isKron _ _ _ _ _ _) hr hc))).eqTrans
    (Prf.eqTrans ?_ ((isKron_at (kron_isKron _ _ _ _ _ _) hr hc).eqTrans
      (qmul_congr (.eqRefl _) (matAdd_at _ _ _ _ _ _ hrr hrc))).eqSymm)
  ipra_gauss_eq

theorem matScale_kron_left (c A B m1 m2 : PTm n) :
    Γ ⊢[PRAAx]
      same (matScale c (kron A B m1 m1 m2 m2) (m1 * m2) (m1 * m2))
        (kron (matScale c A m1 m1) B m1 m1 m2 m2) (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hr, hc] using [subst_matScale, subst_kron, PTm.subst_mul]
  have hm2Pos := lt_factor_right hr
  have hqr := Division.quo_lt_of_lt_mul hm2Pos (lt_congr (.eqRefl _) (mul_comm _ _) hr)
  have hqc := Division.quo_lt_of_lt_mul hm2Pos (lt_congr (.eqRefl _) (mul_comm _ _) hc)
  refine ((matScale_at _ _ _ _ _ _ hr hc).eqTrans
      (qmul_congr (.eqRefl _) (isKron_at (kron_isKron _ _ _ _ _ _) hr hc))).eqTrans
    (Prf.eqTrans ?_ ((isKron_at (kron_isKron _ _ _ _ _ _) hr hc).eqTrans
      (qmul_congr (matScale_at _ _ _ _ _ _ hqr hqc) (.eqRefl _))).eqSymm)
  ipra_gauss_eq

theorem matScale_kron_right (c A B m1 m2 : PTm n) :
    Γ ⊢[PRAAx]
      same (matScale c (kron A B m1 m1 m2 m2) (m1 * m2) (m1 * m2))
        (kron A (matScale c B m2 m2) m1 m1 m2 m2) (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hr, hc] using [subst_matScale, subst_kron, PTm.subst_mul]
  have hm2Pos := lt_factor_right hr
  have hrr := (div_mod_at (x := var 1) hm2Pos).andE₂
  have hrc := (div_mod_at (x := var 0) hm2Pos).andE₂
  refine ((matScale_at _ _ _ _ _ _ hr hc).eqTrans
      (qmul_congr (.eqRefl _) (isKron_at (kron_isKron _ _ _ _ _ _) hr hc))).eqTrans
    (Prf.eqTrans ?_ ((isKron_at (kron_isKron _ _ _ _ _ _) hr hc).eqTrans
      (qmul_congr (.eqRefl _) (matScale_at _ _ _ _ _ _ hrr hrc))).eqSymm)
  ipra_gauss_eq

theorem matSub_kron_left (A1 A2 B m1 m2 : PTm n) :
    Γ ⊢[PRAAx]
      same (matSub (kron A1 B m1 m1 m2 m2) (kron A2 B m1 m1 m2 m2) (m1 * m2) (m1 * m2))
        (kron (matSub A1 A2 m1 m1) B m1 m1 m2 m2) (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hr, hc] using [subst_matSub, subst_kron, PTm.subst_mul]
  have hm2Pos := lt_factor_right hr
  have hqr := Division.quo_lt_of_lt_mul hm2Pos (lt_congr (.eqRefl _) (mul_comm _ _) hr)
  have hqc := Division.quo_lt_of_lt_mul hm2Pos (lt_congr (.eqRefl _) (mul_comm _ _) hc)
  refine ((matSub_at _ _ _ _ _ _ hr hc).eqTrans
      (qsub_congr (isKron_at (kron_isKron _ _ _ _ _ _) hr hc)
        (isKron_at (kron_isKron _ _ _ _ _ _) hr hc))).eqTrans
    (Prf.eqTrans ?_ ((isKron_at (kron_isKron _ _ _ _ _ _) hr hc).eqTrans
      (qmul_congr (matSub_at _ _ _ _ _ _ hqr hqc) (.eqRefl _))).eqSymm)
  ipra_gauss_eq

theorem matSub_kron_right (A B1 B2 m1 m2 : PTm n) :
    Γ ⊢[PRAAx]
      same (matSub (kron A B1 m1 m1 m2 m2) (kron A B2 m1 m1 m2 m2) (m1 * m2) (m1 * m2))
        (kron A (matSub B1 B2 m2 m2) m1 m1 m2 m2) (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hr, hc] using [subst_matSub, subst_kron, PTm.subst_mul]
  have hm2Pos := lt_factor_right hr
  have hrr := (div_mod_at (x := var 1) hm2Pos).andE₂
  have hrc := (div_mod_at (x := var 0) hm2Pos).andE₂
  refine ((matSub_at _ _ _ _ _ _ hr hc).eqTrans
      (qsub_congr (isKron_at (kron_isKron _ _ _ _ _ _) hr hc)
        (isKron_at (kron_isKron _ _ _ _ _ _) hr hc))).eqTrans
    (Prf.eqTrans ?_ ((isKron_at (kron_isKron _ _ _ _ _ _) hr hc).eqTrans
      (qmul_congr (.eqRefl _) (matSub_at _ _ _ _ _ _ hrr hrc))).eqSymm)
  ipra_gauss_eq

theorem kron_matZero_right (A m1 m2 : PTm n) :
    Γ ⊢[PRAAx] same (kron A (matZero m2 m2) m1 m1 m2 m2) (matZero (m1 * m2) (m1 * m2)) (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hr, hc] using [subst_kron, subst_matZero, PTm.subst_mul]
  have hm2Pos := lt_factor_right hr
  have hrr := (div_mod_at (x := var 1) hm2Pos).andE₂
  have hrc := (div_mod_at (x := var 0) hm2Pos).andE₂
  exact ((isKron_at (kron_isKron _ _ _ _ _ _) hr hc).eqTrans
      ((qmul_congr (.eqRefl _) (matZero_at _ _ _ _ hrr hrc)).eqTrans (qmul_zero_right _))).eqTrans
    (matZero_at _ _ _ _ hr hc).eqSymm

/-- Coded multiplication matrix `Ω = [[0, -2310], [1, 1]]` for `ω = (1 + √-9239)/2`
satisfying `ω² - ω + 2310 = 0`. -/
def omegaBlock : PTm n :=
  table
    (RationalArithmetic.select (var 0)
      (RationalArithmetic.select (var 1) qzero (qnegative (naturalPoint (num 2310))))
      qone)
    two two zero

/-- Coded multiplication matrix `Ω̄ = I - Ω = [[1, 2310], [-1, 0]]` for `ω̄ = 1 - ω`. -/
def omegaBarBlock : PTm n :=
  table
    (RationalArithmetic.select (var 0)
      (RationalArithmetic.select (var 1) qone (naturalPoint (num 2310)))
      (RationalArithmetic.select (var 1) (qnegative qone) qzero))
    two two zero

ipra_subst omegaBlock [subst_table, RationalArithmetic.subst_select, subst_qzero, subst_qone,
  subst_qnegative, subst_naturalPoint, PTm.subst_num]
ipra_subst omegaBarBlock [subst_table, RationalArithmetic.subst_select, subst_qzero, subst_qone,
  subst_qnegative, subst_naturalPoint, PTm.subst_num]

private theorem omegaBlock_at (i j : PTm n) (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] cell omegaBlock i j ≐
      RationalArithmetic.select i
        (RationalArithmetic.select j qzero (qnegative (naturalPoint (num 2310))))
        qone := by
  refine (table_lookup _ two two zero i j hi hj).eqTrans ?_
  simp only [RationalArithmetic.subst_select, subst_qzero, subst_qone, subst_qnegative,
    subst_naturalPoint, PTm.subst_num, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

private theorem omegaBarBlock_at (i j : PTm n) (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] cell omegaBarBlock i j ≐
      RationalArithmetic.select i
        (RationalArithmetic.select j qone (naturalPoint (num 2310)))
        (RationalArithmetic.select j (qnegative qone) qzero) := by
  refine (table_lookup _ two two zero i j hi hj).eqTrans ?_
  simp only [RationalArithmetic.subst_select, subst_qzero, subst_qone, subst_qnegative,
    subst_naturalPoint, PTm.subst_num, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

theorem omegaBlock00 : Γ ⊢[PRAAx] cell (omegaBlock : PTm n) zero zero ≐ qzero :=
  (omegaBlock_at zero zero l02 l02).eqTrans
    ((RationalArithmetic.select_zero _ _ _ (.eqRefl zero)).eqTrans
      (RationalArithmetic.select_zero _ _ _ (.eqRefl zero)))

theorem omegaBlock01 : Γ ⊢[PRAAx] cell (omegaBlock : PTm n) zero one ≐ qnegative (naturalPoint (num 2310)) :=
  (omegaBlock_at zero one l02 l12).eqTrans
    ((RationalArithmetic.select_zero _ _ _ (.eqRefl zero)).eqTrans
      (RationalArithmetic.select_one _ _ _ (.eqRefl one)))

theorem omegaBlock10 : Γ ⊢[PRAAx] cell (omegaBlock : PTm n) one zero ≐ qone :=
  (omegaBlock_at one zero l12 l02).eqTrans (RationalArithmetic.select_one _ _ _ (.eqRefl one))

theorem omegaBlock11 : Γ ⊢[PRAAx] cell (omegaBlock : PTm n) one one ≐ qone :=
  (omegaBlock_at one one l12 l12).eqTrans (RationalArithmetic.select_one _ _ _ (.eqRefl one))

theorem omegaBarBlock00 : Γ ⊢[PRAAx] cell (omegaBarBlock : PTm n) zero zero ≐ qone :=
  (omegaBarBlock_at zero zero l02 l02).eqTrans
    ((RationalArithmetic.select_zero _ _ _ (.eqRefl zero)).eqTrans
      (RationalArithmetic.select_zero _ _ _ (.eqRefl zero)))

theorem omegaBarBlock01 : Γ ⊢[PRAAx] cell (omegaBarBlock : PTm n) zero one ≐ naturalPoint (num 2310) :=
  (omegaBarBlock_at zero one l02 l12).eqTrans
    ((RationalArithmetic.select_zero _ _ _ (.eqRefl zero)).eqTrans
      (RationalArithmetic.select_one _ _ _ (.eqRefl one)))

theorem omegaBarBlock10 : Γ ⊢[PRAAx] cell (omegaBarBlock : PTm n) one zero ≐ qnegative qone :=
  (omegaBarBlock_at one zero l12 l02).eqTrans
    ((RationalArithmetic.select_one _ _ _ (.eqRefl one)).eqTrans
      (RationalArithmetic.select_zero _ _ _ (.eqRefl zero)))

theorem omegaBarBlock11 : Γ ⊢[PRAAx] cell (omegaBarBlock : PTm n) one one ≐ qzero :=
  (omegaBarBlock_at one one l12 l12).eqTrans
    ((RationalArithmetic.select_one _ _ _ (.eqRefl one)).eqTrans
      (RationalArithmetic.select_one _ _ _ (.eqRefl one)))

theorem omegaBlock_canonical : Γ ⊢[PRAAx] canonicalCells (omegaBlock : PTm n) two two := by
  unfold canonicalCells SpreadCodedMatrixAlgebra.canonicalRow
  ipra_enter [hi, hj] using [subst_omegaBlock, subst_cell]
  ipra_rcases lt_two_cases hi as i0 | i1 with [hj]
  · ipra_rcases lt_two_cases hj as j0 | j1 with [i0]
    · exact canonical_congr ((cellc _ i0 j0).eqTrans omegaBlock00) qzero_canonical
    · exact canonical_congr ((cellc _ i0 j1).eqTrans omegaBlock01)
        (qnegative_canonical _)
  · ipra_rcases lt_two_cases hj as j0 | j1 with [i1]
    · exact canonical_congr ((cellc _ i1 j0).eqTrans omegaBlock10) qone_canonical
    · exact canonical_congr ((cellc _ i1 j1).eqTrans omegaBlock11) qone_canonical

theorem integerCells_omegaBlock : Γ ⊢[PRAAx] integerCells (omegaBlock : PTm n) two := by
  unfold integerCells SpreadCodedKroneckerDeterminant.integerRow
  ipra_enter [hi, hj] using [subst_omegaBlock, subst_cell]
  ipra_rcases lt_two_cases hi as i0 | i1 with [hj]
  · ipra_rcases lt_two_cases hj as j0 | j1 with [i0]
    · exact isIntCell_congr ((cellc _ i0 j0).eqTrans omegaBlock00).eqSymm isIntCell_qzero
    · exact isIntCell_congr ((cellc _ i0 j1).eqTrans omegaBlock01).eqSymm
        (isIntCell_qnegative (SpreadCodedKroneckerDeterminant.isIntCell_natural (num 2310)))
  · ipra_rcases lt_two_cases hj as j0 | j1 with [i1]
    · exact isIntCell_congr ((cellc _ i1 j0).eqTrans omegaBlock10).eqSymm
        SpreadCodedKroneckerDeterminant.isIntCell_qone
    · exact isIntCell_congr ((cellc _ i1 j1).eqTrans omegaBlock11).eqSymm
        SpreadCodedKroneckerDeterminant.isIntCell_qone

theorem omegaBlock_add_bar :
    Γ ⊢[PRAAx] same (matAdd omegaBlock omegaBarBlock two two) (matId two) two two := by
  refine same_of_cells2 ?_ ?_ ?_ ?_
  · refine (matAdd_at _ _ _ _ zero zero l02 l02).eqTrans
      ((qadd_congr omegaBlock00 omegaBarBlock00).eqTrans (Prf.eqTrans ?_
        ((delta_equal zero zero (.eqRefl zero)).eqSymm.eqTrans (matId_at two zero zero l02 l02).eqSymm)))
    ipra_gauss_eq
  · refine (matAdd_at _ _ _ _ zero one l02 l12).eqTrans
      ((qadd_congr omegaBlock01 omegaBarBlock01).eqTrans (Prf.eqTrans ?_
        ((delta_unequal zero one ne01).eqSymm.eqTrans (matId_at two zero one l02 l12).eqSymm)))
    unfold naturalPoint; ipra_gauss_eq
  · refine (matAdd_at _ _ _ _ one zero l12 l02).eqTrans
      ((qadd_congr omegaBlock10 omegaBarBlock10).eqTrans (Prf.eqTrans ?_
        ((delta_unequal one zero ne10).eqSymm.eqTrans (matId_at two one zero l12 l02).eqSymm)))
    ipra_gauss_eq
  · refine (matAdd_at _ _ _ _ one one l12 l12).eqTrans
      ((qadd_congr omegaBlock11 omegaBarBlock11).eqTrans (Prf.eqTrans ?_
        ((delta_equal one one (.eqRefl one)).eqSymm.eqTrans (matId_at two one one l12 l12).eqSymm)))
    ipra_gauss_eq

theorem omegaBlock_sub_id :
    Γ ⊢[PRAAx] same (matSub (matId two) omegaBlock two two) omegaBarBlock two two := by
  refine same_of_cells2 ?_ ?_ ?_ ?_
  · refine (matSub_at _ _ _ _ zero zero l02 l02).eqTrans
      ((qsub_congr ((matId_at two zero zero l02 l02).eqTrans (delta_equal zero zero (.eqRefl zero))) omegaBlock00).eqTrans
        (Prf.eqTrans ?_ omegaBarBlock00.eqSymm))
    ipra_gauss_eq
  · refine (matSub_at _ _ _ _ zero one l02 l12).eqTrans
      ((qsub_congr ((matId_at two zero one l02 l12).eqTrans (delta_unequal zero one ne01)) omegaBlock01).eqTrans
        (Prf.eqTrans ?_ omegaBarBlock01.eqSymm))
    unfold naturalPoint; ipra_gauss_eq
  · refine (matSub_at _ _ _ _ one zero l12 l02).eqTrans
      ((qsub_congr ((matId_at two one zero l12 l02).eqTrans (delta_unequal one zero ne10)) omegaBlock10).eqTrans
        (Prf.eqTrans ?_ omegaBarBlock10.eqSymm))
    ipra_gauss_eq
  · refine (matSub_at _ _ _ _ one one l12 l12).eqTrans
      ((qsub_congr ((matId_at two one one l12 l12).eqTrans (delta_equal one one (.eqRefl one))) omegaBlock11).eqTrans
        (Prf.eqTrans ?_ omegaBarBlock11.eqSymm))
    ipra_gauss_eq

theorem omegaBarBlock_mul :
    Γ ⊢[PRAAx] same (rightMap omegaBarBlock omegaBlock two two two)
      (matScale (naturalPoint (num 2310)) (matId two) two two) two two := by
  refine same_of_cells2 ?_ ?_ ?_ ?_
  · have hL := (prod_cell2 (Γ := Γ) omegaBarBlock omegaBlock zero zero l02 l02).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr omegaBarBlock00 omegaBlock00)) (qmul_congr omegaBarBlock01 omegaBlock10))
    have hR := (matScale_at (Γ := Γ) (naturalPoint (num 2310)) (matId two) two two zero zero l02 l02).eqTrans
      (qmul_congr (.eqRefl _) ((matId_at two zero zero l02 l02).eqTrans (delta_equal zero zero (.eqRefl zero))))
    refine hL.eqTrans (Prf.eqTrans ?_ hR.eqSymm)
    unfold naturalPoint; ipra_gauss_eq
  · have hL := (prod_cell2 (Γ := Γ) omegaBarBlock omegaBlock zero one l02 l12).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr omegaBarBlock00 omegaBlock01)) (qmul_congr omegaBarBlock01 omegaBlock11))
    have hR := (matScale_at (Γ := Γ) (naturalPoint (num 2310)) (matId two) two two zero one l02 l12).eqTrans
      (qmul_congr (.eqRefl _) ((matId_at two zero one l02 l12).eqTrans (delta_unequal zero one ne01)))
    refine hL.eqTrans (Prf.eqTrans ?_ hR.eqSymm)
    unfold naturalPoint; ipra_gauss_eq
  · have hL := (prod_cell2 (Γ := Γ) omegaBarBlock omegaBlock one zero l12 l02).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr omegaBarBlock10 omegaBlock00)) (qmul_congr omegaBarBlock11 omegaBlock10))
    have hR := (matScale_at (Γ := Γ) (naturalPoint (num 2310)) (matId two) two two one zero l12 l02).eqTrans
      (qmul_congr (.eqRefl _) ((matId_at two one zero l12 l02).eqTrans (delta_unequal one zero ne10)))
    refine hL.eqTrans (Prf.eqTrans ?_ hR.eqSymm)
    unfold naturalPoint; ipra_gauss_eq
  · have hL := (prod_cell2 (Γ := Γ) omegaBarBlock omegaBlock one one l12 l12).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr omegaBarBlock10 omegaBlock01)) (qmul_congr omegaBarBlock11 omegaBlock11))
    have hR := (matScale_at (Γ := Γ) (naturalPoint (num 2310)) (matId two) two two one one l12 l12).eqTrans
      (qmul_congr (.eqRefl _) ((matId_at two one one l12 l12).eqTrans (delta_equal one one (.eqRefl one))))
    refine hL.eqTrans (Prf.eqTrans ?_ hR.eqSymm)
    unfold naturalPoint; ipra_gauss_eq

theorem omegaBlock_sq_eq :
    Γ ⊢[PRAAx] same (rightMap omegaBlock omegaBlock two two two)
      (matSub omegaBlock (matScale (naturalPoint (num 2310)) (matId two) two two) two two) two two := by
  refine same_of_cells2 ?_ ?_ ?_ ?_
  · have hL := (prod_cell2 (Γ := Γ) omegaBlock omegaBlock zero zero l02 l02).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr omegaBlock00 omegaBlock00)) (qmul_congr omegaBlock01 omegaBlock10))
    have hR := (matSub_at (Γ := Γ) omegaBlock (matScale (naturalPoint (num 2310)) (matId two) two two) two two zero zero l02 l02).eqTrans
      (qsub_congr omegaBlock00 ((matScale_at _ _ two two zero zero l02 l02).eqTrans
        (qmul_congr (.eqRefl _) ((matId_at two zero zero l02 l02).eqTrans (delta_equal zero zero (.eqRefl zero))))))
    refine hL.eqTrans (Prf.eqTrans ?_ hR.eqSymm)
    unfold naturalPoint; ipra_gauss_eq
  · have hL := (prod_cell2 (Γ := Γ) omegaBlock omegaBlock zero one l02 l12).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr omegaBlock00 omegaBlock01)) (qmul_congr omegaBlock01 omegaBlock11))
    have hR := (matSub_at (Γ := Γ) omegaBlock (matScale (naturalPoint (num 2310)) (matId two) two two) two two zero one l02 l12).eqTrans
      (qsub_congr omegaBlock01 ((matScale_at _ _ two two zero one l02 l12).eqTrans
        (qmul_congr (.eqRefl _) ((matId_at two zero one l02 l12).eqTrans (delta_unequal zero one ne01)))))
    refine hL.eqTrans (Prf.eqTrans ?_ hR.eqSymm)
    unfold naturalPoint; ipra_gauss_eq
  · have hL := (prod_cell2 (Γ := Γ) omegaBlock omegaBlock one zero l12 l02).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr omegaBlock10 omegaBlock00)) (qmul_congr omegaBlock11 omegaBlock10))
    have hR := (matSub_at (Γ := Γ) omegaBlock (matScale (naturalPoint (num 2310)) (matId two) two two) two two one zero l12 l02).eqTrans
      (qsub_congr omegaBlock10 ((matScale_at _ _ two two one zero l12 l02).eqTrans
        (qmul_congr (.eqRefl _) ((matId_at two one zero l12 l02).eqTrans (delta_unequal one zero ne10)))))
    refine hL.eqTrans (Prf.eqTrans ?_ hR.eqSymm)
    unfold naturalPoint; ipra_gauss_eq
  · have hL := (prod_cell2 (Γ := Γ) omegaBlock omegaBlock one one l12 l12).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr omegaBlock10 omegaBlock01)) (qmul_congr omegaBlock11 omegaBlock11))
    have hR := (matSub_at (Γ := Γ) omegaBlock (matScale (naturalPoint (num 2310)) (matId two) two two) two two one one l12 l12).eqTrans
      (qsub_congr omegaBlock11 ((matScale_at _ _ two two one one l12 l12).eqTrans
        (qmul_congr (.eqRefl _) ((matId_at two one one l12 l12).eqTrans (delta_equal one one (.eqRefl one))))))
    refine hL.eqTrans (Prf.eqTrans ?_ hR.eqSymm)
    unfold naturalPoint; ipra_gauss_eq

theorem omegaBlock_quadratic :
    Γ ⊢[PRAAx]
      same (matAdd (rightMap omegaBlock omegaBlock two two two)
        (matScale (naturalPoint (num 2310)) (matId two) two two) two two) omegaBlock two two := by
  refine chain (matAdd_congr omegaBlock_sq_eq (same_refl _ two two)) ?_
  unfold same row
  ipra_enter [hi, hj] using [subst_matAdd, subst_matSub, subst_matScale, subst_matId, subst_omegaBlock]
  have hc := canonical_at omegaBlock_canonical hi hj
  refine (matAdd_at _ _ _ _ _ _ hi hj).eqTrans
    ((qadd_congr (matSub_at _ _ _ _ _ _ hi hj) (.eqRefl _)).eqTrans (Prf.eqTrans ?_ (qadd_zero_right _ hc)))
  ipra_gauss_eq

theorem block_omega_adjoint :
    Γ ⊢[PRAAx]
      same (rightMap (adjoint omegaBlock two two) block two two two)
        (rightMap block omegaBarBlock two two two) two two := by
  have ha00 := (adjoint_at (Γ := Γ) omegaBlock two two zero zero l02 l02).eqTrans
    ((point_congr omegaBlock00).eqTrans point_zero)
  have ha01 := (adjoint_at (Γ := Γ) omegaBlock two two one zero l12 l02).eqTrans
    ((point_congr omegaBlock10).eqTrans point_one)
  have ha10 : Γ ⊢[PRAAx] cell (adjoint omegaBlock two two) one zero ≐ qnegative (naturalPoint (num 2310)) :=
    (adjoint_at omegaBlock two two zero one l02 l12).eqTrans
      ((point_congr omegaBlock01).eqTrans
        ((GaussianRationalConjugation.point_negative (naturalPoint (num 2310))).eqTrans
          (qnegative_congr (SpreadCodedTowerHenselSeed.point_naturalPoint (num 2310)))))
  have ha11 := (adjoint_at (Γ := Γ) omegaBlock two two one one l12 l12).eqTrans
    ((point_congr omegaBlock11).eqTrans point_one)
  refine same_of_cells2 ?_ ?_ ?_ ?_
  · have hL := (prod_cell2 (Γ := Γ) (adjoint omegaBlock two two) block zero zero l02 l02).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr ha00 block00)) (qmul_congr ha01 block10))
    have hR := (prod_cell2 (Γ := Γ) block omegaBarBlock zero zero l02 l02).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr block00 omegaBarBlock00)) (qmul_congr block01 omegaBarBlock10))
    refine hL.eqTrans (Prf.eqTrans ?_ hR.eqSymm)
    unfold naturalPoint; ipra_gauss_eq
  · have hL := (prod_cell2 (Γ := Γ) (adjoint omegaBlock two two) block zero one l02 l12).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr ha00 block01)) (qmul_congr ha01 block11))
    have hR := (prod_cell2 (Γ := Γ) block omegaBarBlock zero one l02 l12).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr block00 omegaBarBlock01)) (qmul_congr block01 omegaBarBlock11))
    refine hL.eqTrans (Prf.eqTrans ?_ hR.eqSymm)
    unfold naturalPoint; ipra_gauss_eq
  · have hL := (prod_cell2 (Γ := Γ) (adjoint omegaBlock two two) block one zero l12 l02).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr ha10 block00)) (qmul_congr ha11 block10))
    have hR := (prod_cell2 (Γ := Γ) block omegaBarBlock one zero l12 l02).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr block10 omegaBarBlock00)) (qmul_congr block11 omegaBarBlock10))
    refine hL.eqTrans (Prf.eqTrans ?_ hR.eqSymm)
    unfold naturalPoint; ipra_gauss_eq
  · have hL := (prod_cell2 (Γ := Γ) (adjoint omegaBlock two two) block one one l12 l12).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr ha10 block01)) (qmul_congr ha11 block11))
    have hR := (prod_cell2 (Γ := Γ) block omegaBarBlock one one l12 l12).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr block10 omegaBarBlock01)) (qmul_congr block11 omegaBarBlock11))
    refine hL.eqTrans (Prf.eqTrans ?_ hR.eqSymm)
    unfold naturalPoint; ipra_gauss_eq

theorem block_pull_omega :
    Γ ⊢[PRAAx]
      same (pull block omegaBlock two) (matScale (naturalPoint (num 2310)) block two two) two two := by
  have hCanB := canonical_of_same (flip (self_adjoint_block (Γ := Γ))) (adjoint_canonical block two two)
  exact chain (flip (assoc (adjoint omegaBlock two two) block omegaBlock two two two two))
    (chain (post omegaBlock two block_omega_adjoint)
      (chain (assoc block omegaBarBlock omegaBlock two two two two)
        (chain (pre block two omegaBarBlock_mul)
          (chain (rightMap_scale_right (naturalPoint (num 2310)) block (matId two) two two two)
            (matScale_congr (.eqRefl _) (rightMap_id_right block two two hCanB))))))

theorem block_mul_adjBlock_same :
    Γ ⊢[PRAAx] same (rightMap block adjBlock two two two) (matScale (naturalPoint (num 9239)) (matId two) two two) two two :=
  SpreadCodedTowerHenselSeed.rightMap_scale_id_of_product_diagonal SpreadCodedKroneckerDeterminant.block_mul_adjBlock

theorem adjBlock_mul_block_same :
    Γ ⊢[PRAAx] same (rightMap adjBlock block two two two) (matScale (naturalPoint (num 9239)) (matId two) two two) two two :=
  SpreadCodedTowerHenselSeed.rightMap_commute_of_self_adjoint
    self_adjoint_block SpreadCodedTowerHenselSeed.self_adjoint_adjBlock
    (SpreadCodedTowerHenselSeed.point_naturalPoint (num 9239)) block_mul_adjBlock_same

def omegaMat (W : PTm n) : PTm n := kron omegaBlock (matId W) two two W W
def omegaBarMat (W : PTm n) : PTm n := kron omegaBarBlock (matId W) two two W W
def blockIdMat (W : PTm n) : PTm n := kron block (matId W) two two W W
def adjBlockIdMat (W : PTm n) : PTm n := kron adjBlock (matId W) two two W W

ipra_subst omegaMat [subst_kron, subst_omegaBlock, subst_matId]
ipra_subst omegaBarMat [subst_kron, subst_omegaBarBlock, subst_matId]
ipra_subst blockIdMat [subst_kron, subst_block, subst_matId]
ipra_subst adjBlockIdMat [subst_kron, subst_adjBlock, subst_matId]

theorem omegaMat_canonical (W : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (omegaMat W) (two * W) (two * W) :=
  kron_canonical omegaBlock (matId W) two two W W

theorem omegaMat_integer (W : PTm n) :
    Γ ⊢[PRAAx] integerCells (omegaMat W) (two * W) :=
  integerCells_of_isKron (kron_isKron omegaBlock (matId W) two two W W)
    integerCells_omegaBlock
    (by
      unfold integerCells SpreadCodedKroneckerDeterminant.integerRow
      ipra_enter [hi, hj] using [subst_matId, subst_cell]
      refine isIntCell_congr (matId_at _ _ _ hi hj).eqSymm ?_
      exact .orE (eq_or_ne (var 1) (var 0))
        (isIntCell_congr (delta_equal _ _ Prf.hyp0).eqSymm SpreadCodedKroneckerDeterminant.isIntCell_qone)
        (isIntCell_congr (delta_unequal _ _ Prf.hyp0).eqSymm isIntCell_qzero))

theorem blockIdMat_canonical (W : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (blockIdMat W) (two * W) (two * W) :=
  kron_canonical block (matId W) two two W W

theorem blockIdMat_self_adjoint (W : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (blockIdMat W) (two * W) (two * W)) (blockIdMat W) (two * W) (two * W) :=
  self_adjoint_kron (kron_isKron block (matId W) two two W W)
    self_adjoint_block (adjoint_id W)

theorem blockIdMat_mul_adj (W : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (adjBlockIdMat W) (blockIdMat W) (two * W) (two * W) (two * W))
      (matScale (naturalPoint (num 9239)) (matId (two * W)) (two * W) (two * W)) (two * W) (two * W) :=
  chain (rightMap_kron adjBlock (matId W) block (matId W) two W)
    (chain (kron_same_of_same adjBlock_mul_block_same (rightMap_id_left (matId W) W W (matId_canonical W)))
      (chain (flip (matScale_kron_left (naturalPoint (num 9239)) (matId two) (matId W) two W))
        (matScale_congr (.eqRefl _) (kron_matId two W))))

theorem omegaMat_add_bar (W : PTm n) :
    Γ ⊢[PRAAx] same (matAdd (omegaMat W) (omegaBarMat W) (two * W) (two * W))
      (matId (two * W)) (two * W) (two * W) :=
  chain (matAdd_kron_left omegaBlock omegaBarBlock (matId W) two W)
    (chain (kron_same_of_same omegaBlock_add_bar (same_refl (matId W) W W)) (kron_matId two W))

theorem omegaMat_sub_id (W : PTm n) :
    Γ ⊢[PRAAx] same (matSub (matId (two * W)) (omegaMat W) (two * W) (two * W))
      (omegaBarMat W) (two * W) (two * W) :=
  chain (matSub_congr (flip (kron_matId two W)) (same_refl _ _ _))
    (chain (matSub_kron_left (matId two) omegaBlock (matId W) two W)
      (kron_same_of_same omegaBlock_sub_id (same_refl (matId W) W W)))

theorem omegaMat_quadratic (W : PTm n) :
    Γ ⊢[PRAAx]
      same (matAdd (rightMap (omegaMat W) (omegaMat W) (two * W) (two * W) (two * W))
        (matScale (naturalPoint (num 2310)) (matId (two * W)) (two * W) (two * W)) (two * W) (two * W))
        (omegaMat W) (two * W) (two * W) := by
  have hSq := chain (rightMap_kron (Γ := Γ) omegaBlock (matId W) omegaBlock (matId W) two W)
    (kron_same_of_same (same_refl (rightMap omegaBlock omegaBlock two two two) two two)
      (rightMap_id_left (matId W) W W (matId_canonical W)))
  have hSc := chain (matScale_congr (.eqRefl (naturalPoint (num 2310))) (flip (kron_matId (Γ := Γ) two W)))
    (matScale_kron_left (naturalPoint (num 2310)) (matId two) (matId W) two W)
  exact chain (matAdd_congr hSq hSc)
    (chain (matAdd_kron_left _ _ (matId W) two W)
      (kron_same_of_same omegaBlock_quadratic (same_refl (matId W) W W)))

theorem kron_block_omega_adjoint {C W : PTm n} (hC : Γ ⊢[PRAAx] canonicalCells C W W) :
    Γ ⊢[PRAAx]
      same (rightMap (adjoint (omegaMat W) (two * W) (two * W)) (kron block C two two W W) (two * W) (two * W) (two * W))
        (rightMap (kron block C two two W W) (omegaBarMat W) (two * W) (two * W) (two * W)) (two * W) (two * W) := by
  have hAdj := post (kron block C two two W W) (two * W)
    (chain (adjoint_kron (Γ := Γ) omegaBlock (matId W) two W)
      (kron_same_of_same (same_refl (adjoint omegaBlock two two) two two) (adjoint_id W)))
  have hL := chain hAdj (chain (rightMap_kron (adjoint omegaBlock two two) (matId W) block C two W)
    (kron_same_of_same block_omega_adjoint (rightMap_id_left C W W hC)))
  have hR := chain (rightMap_kron block C omegaBarBlock (matId W) two W)
    (kron_same_of_same (same_refl (rightMap block omegaBarBlock two two two) two two) (rightMap_id_right C W W hC))
  exact chain hL (flip hR)

theorem kron_block_pull_omega {C W : PTm n} (hC : Γ ⊢[PRAAx] canonicalCells C W W) :
    Γ ⊢[PRAAx]
      same (pull (kron block C two two W W) (omegaMat W) (two * W))
        (matScale (naturalPoint (num 2310)) (kron block C two two W W) (two * W) (two * W))
        (two * W) (two * W) := by
  have hAdj := post (rightMap (kron block C two two W W) (omegaMat W) (two * W) (two * W) (two * W)) (two * W)
    (chain (adjoint_kron (Γ := Γ) omegaBlock (matId W) two W)
      (kron_same_of_same (same_refl (adjoint omegaBlock two two) two two) (adjoint_id W)))
  have hRM := pre (kron (adjoint omegaBlock two two) (matId W) two two W W) (two * W)
    (chain (rightMap_kron block C omegaBlock (matId W) two W)
      (kron_same_of_same (same_refl (rightMap block omegaBlock two two two) two two) (rightMap_id_right C W W hC)))
  have hProd := chain (rightMap_kron (Γ := Γ) (adjoint omegaBlock two two) (matId W)
      (rightMap block omegaBlock two two two) C two W)
    (kron_same_of_same block_pull_omega (rightMap_id_left C W W hC))
  exact chain hAdj (chain hRM (chain hProd (flip (matScale_kron_left (naturalPoint (num 2310)) block C two W))))

theorem general_lattice_pull_omega (P E : PTm 2) (L x : PTm n)
    (hBases : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x)))) :
    let w := iterWidth P E L x
    Γ ⊢[PRAAx]
      same (pull (generalLattice P E L x) (omegaMat w) (two * w))
        (matScale (naturalPoint (num 2310)) (generalLattice P E L x) (two * w) (two * w))
        (two * w) (two * w) := by
  have hSpec := iter_spec P E L x hBases
  exact kron_block_pull_omega (canonicalCells_of_integerCells hSpec.andE₂.andE₂.andE₁)

private theorem tower_width_eq (s e : PTm n) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    Γ ⊢[PRAAx] iterWidth bases (exponents towerAlpha towerBeta) (num 5) (pairT s e) ≐ phi q := by
  intro q
  have hAlpha : Γ ⊢[PRAAx] inst1 towerAlpha (pairT s e) ≐ succ (succ (succ s)) := by
    simp only [towerAlpha, inst1, PTm.subst_succ, subst_fstT, Syn.subst_var, Matrix.cons_val_zero]
    exact congrSucc (congrSucc (congrSucc (fst_pair s e)))
  have hBeta : Γ ⊢[PRAAx] inst1 towerBeta (pairT s e) ≐ succ e := by
    simp only [towerBeta, inst1, PTm.subst_succ, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
    exact congrSucc (snd_pair s e)
  have hCond : Γ ⊢[PRAAx] conductor (inst1 towerAlpha (pairT s e)) (inst1 towerBeta (pairT s e)) ≐ q := by
    refine Prf.eqTrans ?_ (tower_conductor s e).eqSymm
    ipra_congr (conductor (var 0) (var 1) : PTm 2) with [hAlpha, hBeta]
      using [SpreadNeighborOrdinaryConductor.subst_conductor]
  have hPhi : Γ ⊢[PRAAx] phi (conductor (inst1 towerAlpha (pairT s e)) (inst1 towerBeta (pairT s e))) ≐ phi q := by
    ipra_congr (phi (var 0) : PTm 1) with [hCond] using [phi]
  exact (SpreadNeighborOrdinaryConductor.degree_totient towerAlpha towerBeta (pairT s e)).eqTrans hPhi

private theorem tower_lattice_kron_eq (s e : PTm n) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let C := ordinaryCycForm towerAlpha towerBeta (pairT s e)
    let W := phi q
    Γ ⊢[PRAAx] same (towerLattice s e) (kron block C two two W W) (two * W) (two * W) := by
  intro q C W
  have hW := tower_width_eq (Γ := Γ) s e
  have hEq : Γ ⊢[PRAAx] towerLattice s e ≐ kron block C two two W W := by
    unfold towerLattice SpreadCodedCyclotomicGramInverse.ordinaryLattice
    ipra_congr (kron block (var 0) two two (var 1) (var 1) : PTm 2)
      with [.eqRefl C, hW] using [subst_kron, subst_block, PTm.subst_succ, PTm.subst_zero]
  exact same_of_eq hEq

theorem tower_lattice_pull_omega (s e : PTm n) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let W := phi q
    let N := two * W
    Γ ⊢[PRAAx]
      same (pull (towerLattice s e) (omegaMat W) N)
        (matScale (naturalPoint (num 2310)) (towerLattice s e) N N) N N := by
  intro q W N
  have hKron := tower_lattice_kron_eq (Γ := Γ) s e
  have hCint := (iter_spec bases (exponents towerAlpha towerBeta) (num 5) (pairT s e)
    (bases_guard (Γ := Γ) (num 5) (pairT s e))).andE₂.andE₂.andE₁
  have hW := tower_width_eq (Γ := Γ) s e
  have hCcan := canonicalCells_congr_dim hW hW (canonicalCells_of_integerCells hCint)
  have hPull := kron_block_pull_omega hCcan
  exact chain (pull_congr hKron (same_refl (omegaMat W) N N))
    (chain hPull (matScale_congr (.eqRefl _) (flip hKron)))

end CodedCMOrder

/-! ## Section 3: Variable-Rank `𝒪_K`-Linearity (`codedRealify`, `unrealify0`, `unrealify1`) -/

section OrderLinearity

private def subBlockBody : PTm 3 :=
  cell (fstT (var 2))
    (sndT (sndT (sndT (var 2))) * fstT (sndT (var 2)) + var 0)
    (sndT (sndT (sndT (var 2))) * fstT (sndT (sndT (var 2))) + var 1)

def subBlock (U a b W : PTm n) : PTm n :=
  table subBlockBody W W (pairT U (pairT a (pairT b W)))

def unrealify0 (U W : PTm n) : PTm n := subBlock U zero zero W
def unrealify1 (U W : PTm n) : PTm n := subBlock U one zero W

ipra_subst subBlock [subst_table, subst_pairT]
ipra_subst unrealify0 [subst_subBlock, PTm.subst_zero]
ipra_subst unrealify1 [subst_subBlock, PTm.subst_zero, PTm.subst_succ, one]

theorem subBlock_at (U a b W i j : PTm n) (hi : Γ ⊢[PRAAx] lt i W) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] cell (subBlock U a b W) i j ≐ cell U (W * a + i) (W * b + j) := by
  let x := pairT U (pairT a (pairT b W))
  have hU : Γ ⊢[PRAAx] fstT x ≐ U := fst_pair _ _
  have ha : Γ ⊢[PRAAx] fstT (sndT x) ≐ a := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hb : Γ ⊢[PRAAx] fstT (sndT (sndT x)) ≐ b :=
    (congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hW : Γ ⊢[PRAAx] sndT (sndT (sndT x)) ≐ W :=
    (congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
  refine (table_lookup subBlockBody W W x i j hi hj).eqTrans ?_
  simp only [subBlockBody, subst_cell, subst_fstT, subst_sndT, PTm.subst_add, PTm.subst_mul,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact cell_congr hU (congrAdd (congrMul hW ha) (.eqRefl i)) (congrAdd (congrMul hW hb) (.eqRefl j))

theorem unrealify0_at (U W i j : PTm n) (hi : Γ ⊢[PRAAx] lt i W) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] cell (unrealify0 U W) i j ≐ cell U i j :=
  (subBlock_at U zero zero W i j hi hj).eqTrans
    (cellc U (by ipra_ring : Γ ⊢[PRAAx] W * zero + i ≐ i) (by ipra_ring : Γ ⊢[PRAAx] W * zero + j ≐ j))

theorem unrealify1_at (U W i j : PTm n) (hi : Γ ⊢[PRAAx] lt i W) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] cell (unrealify1 U W) i j ≐ cell U (W + i) j :=
  (subBlock_at U one zero W i j hi hj).eqTrans
    (cellc U (by ipra_ring : Γ ⊢[PRAAx] W * one + i ≐ W + i) (by ipra_ring : Γ ⊢[PRAAx] W * zero + j ≐ j))

theorem unrealify0_canonical {U W : PTm n} (hU : Γ ⊢[PRAAx] canonicalCells U (two * W) (two * W)) :
    Γ ⊢[PRAAx] canonicalCells (unrealify0 U W) W W := by
  unfold canonicalCells SpreadCodedMatrixAlgebra.canonicalRow
  ipra_enter [hi, hj] with [hU] using [subst_unrealify0, subst_cell, subst_canonicalCells, PTm.subst_mul]
  exact canonical_congr (unrealify0_at _ _ _ _ hi hj)
    (canonical_at hU (lt_two_mul_left hi) (lt_two_mul_left hj))

theorem unrealify1_canonical {U W : PTm n} (hU : Γ ⊢[PRAAx] canonicalCells U (two * W) (two * W)) :
    Γ ⊢[PRAAx] canonicalCells (unrealify1 U W) W W := by
  unfold canonicalCells SpreadCodedMatrixAlgebra.canonicalRow
  ipra_enter [hi, hj] with [hU] using [subst_unrealify1, subst_cell, subst_canonicalCells, PTm.subst_mul]
  exact canonical_congr (unrealify1_at _ _ _ _ hi hj)
    (canonical_at hU (lt_two_mul_right hi) (lt_two_mul_left hj))

theorem unrealify0_integer {U W : PTm n} (hU : Γ ⊢[PRAAx] integerCells U (two * W)) :
    Γ ⊢[PRAAx] integerCells (unrealify0 U W) W := by
  unfold integerCells SpreadCodedKroneckerDeterminant.integerRow
  ipra_enter [hi, hj] with [hU] using [subst_unrealify0, subst_cell, subst_integerCells, PTm.subst_mul]
  exact isIntCell_congr (unrealify0_at _ _ _ _ hi hj).eqSymm
    (integerCells_at hU (lt_two_mul_left hi) (lt_two_mul_left hj))

theorem unrealify1_integer {U W : PTm n} (hU : Γ ⊢[PRAAx] integerCells U (two * W)) :
    Γ ⊢[PRAAx] integerCells (unrealify1 U W) W := by
  unfold integerCells SpreadCodedKroneckerDeterminant.integerRow
  ipra_enter [hi, hj] with [hU] using [subst_unrealify1, subst_cell, subst_integerCells, PTm.subst_mul]
  exact isIntCell_congr (unrealify1_at _ _ _ _ hi hj).eqSymm
    (integerCells_at hU (lt_two_mul_right hi) (lt_two_mul_left hj))

def codedRealify (F0 F1 W : PTm n) : PTm n :=
  matAdd (kron (matId two) F0 two two W W) (kron omegaBlock F1 two two W W) (two * W) (two * W)

ipra_subst codedRealify [subst_matAdd, subst_kron, subst_matId, subst_omegaBlock, PTm.subst_mul]

theorem codedRealify_canonical (F0 F1 W : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (codedRealify F0 F1 W) (two * W) (two * W) :=
  matAdd_canonical _ _ (two * W) (two * W)

theorem integerCells_codedRealify {F0 F1 W : PTm n}
    (hF0 : Γ ⊢[PRAAx] integerCells F0 W) (hF1 : Γ ⊢[PRAAx] integerCells F1 W) :
    Γ ⊢[PRAAx] integerCells (codedRealify F0 F1 W) (two * W) := by
  have hI2 : Γ ⊢[PRAAx] integerCells (matId two) two := by
    unfold integerCells SpreadCodedKroneckerDeterminant.integerRow
    ipra_enter [hi, hj] using [subst_matId, subst_cell]
    refine isIntCell_congr (matId_at _ _ _ hi hj).eqSymm ?_
    exact .orE (eq_or_ne (var 1) (var 0))
      (isIntCell_congr (delta_equal _ _ Prf.hyp0).eqSymm SpreadCodedKroneckerDeterminant.isIntCell_qone)
      (isIntCell_congr (delta_unequal _ _ Prf.hyp0).eqSymm isIntCell_qzero)
  exact integerCells_matAdd
    (integerCells_of_isKron (kron_isKron (matId two) F0 two two W W) hI2 hF0)
    (integerCells_of_isKron (kron_isKron omegaBlock F1 two two W W) integerCells_omegaBlock hF1)

theorem codedRealify_block00 {F0 F1 W i j : PTm n}
    (hF0 : Γ ⊢[PRAAx] canonicalCells F0 W W)
    (hi : Γ ⊢[PRAAx] lt i W) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] cell (codedRealify F0 F1 W) i j ≐ cell F0 i j := by
  have hK1 := (cellc (kron (matId two) F0 two two W W)
      (by ipra_ring : Γ ⊢[PRAAx] W * zero + i ≐ i) (by ipra_ring : Γ ⊢[PRAAx] W * zero + j ≐ j)).eqSymm.eqTrans
    ((kron_read (matId two) F0 two two W W zero i zero j l02 hi l02 hj).eqTrans
      ((qmul_congr ((matId_at two zero zero l02 l02).eqTrans (delta_equal zero zero (.eqRefl zero))) (.eqRefl (cell F0 i j))).eqTrans
        (qmul_one_left (canonical_at hF0 hi hj))))
  have hK2 := (cellc (kron omegaBlock F1 two two W W)
      (by ipra_ring : Γ ⊢[PRAAx] W * zero + i ≐ i) (by ipra_ring : Γ ⊢[PRAAx] W * zero + j ≐ j)).eqSymm.eqTrans
    ((kron_read omegaBlock F1 two two W W zero i zero j l02 hi l02 hj).eqTrans
      ((qmul_congr omegaBlock00 (.eqRefl (cell F1 i j))).eqTrans (qmul_zero_left (cell F1 i j))))
  exact (matAdd_at _ _ _ _ i j (lt_two_mul_left hi) (lt_two_mul_left hj)).eqTrans
    ((qadd_congr hK1 hK2).eqTrans (qadd_zero_right _ (canonical_at hF0 hi hj)))

theorem codedRealify_block01 {F0 F1 W i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i W) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] cell (codedRealify F0 F1 W) i (W + j) ≐
      qmul (qnegative (naturalPoint (num 2310))) (cell F1 i j) := by
  have hK1 := (cellc (kron (matId two) F0 two two W W)
      (by ipra_ring : Γ ⊢[PRAAx] W * zero + i ≐ i) (by ipra_ring : Γ ⊢[PRAAx] W * one + j ≐ W + j)).eqSymm.eqTrans
    ((kron_read (matId two) F0 two two W W zero i one j l02 hi l12 hj).eqTrans
      ((qmul_congr ((matId_at two zero one l02 l12).eqTrans (delta_unequal zero one ne01)) (.eqRefl (cell F0 i j))).eqTrans
        (qmul_zero_left (cell F0 i j))))
  have hK2 := (cellc (kron omegaBlock F1 two two W W)
      (by ipra_ring : Γ ⊢[PRAAx] W * zero + i ≐ i) (by ipra_ring : Γ ⊢[PRAAx] W * one + j ≐ W + j)).eqSymm.eqTrans
    ((kron_read omegaBlock F1 two two W W zero i one j l02 hi l12 hj).eqTrans
      (qmul_congr omegaBlock01 (.eqRefl (cell F1 i j))))
  exact (matAdd_at _ _ _ _ i (W + j) (lt_two_mul_left hi) (lt_two_mul_right hj)).eqTrans
    ((qadd_congr hK1 hK2).eqTrans (qadd_zero_left (qmul_canonical _ _)))

theorem codedRealify_block10 {F0 F1 W i j : PTm n}
    (hF1 : Γ ⊢[PRAAx] canonicalCells F1 W W)
    (hi : Γ ⊢[PRAAx] lt i W) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] cell (codedRealify F0 F1 W) (W + i) j ≐ cell F1 i j := by
  have hK1 := (cellc (kron (matId two) F0 two two W W)
      (by ipra_ring : Γ ⊢[PRAAx] W * one + i ≐ W + i) (by ipra_ring : Γ ⊢[PRAAx] W * zero + j ≐ j)).eqSymm.eqTrans
    ((kron_read (matId two) F0 two two W W one i zero j l12 hi l02 hj).eqTrans
      ((qmul_congr ((matId_at two one zero l12 l02).eqTrans (delta_unequal one zero ne10)) (.eqRefl (cell F0 i j))).eqTrans
        (qmul_zero_left (cell F0 i j))))
  have hK2 := (cellc (kron omegaBlock F1 two two W W)
      (by ipra_ring : Γ ⊢[PRAAx] W * one + i ≐ W + i) (by ipra_ring : Γ ⊢[PRAAx] W * zero + j ≐ j)).eqSymm.eqTrans
    ((kron_read omegaBlock F1 two two W W one i zero j l12 hi l02 hj).eqTrans
      ((qmul_congr omegaBlock10 (.eqRefl (cell F1 i j))).eqTrans (qmul_one_left (canonical_at hF1 hi hj))))
  exact (matAdd_at _ _ _ _ (W + i) j (lt_two_mul_right hi) (lt_two_mul_left hj)).eqTrans
    ((qadd_congr hK1 hK2).eqTrans (qadd_zero_left (canonical_at hF1 hi hj)))

theorem codedRealify_block11 {F0 F1 W i j : PTm n}
    (hF0 : Γ ⊢[PRAAx] canonicalCells F0 W W)
    (hF1 : Γ ⊢[PRAAx] canonicalCells F1 W W)
    (hi : Γ ⊢[PRAAx] lt i W) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] cell (codedRealify F0 F1 W) (W + i) (W + j) ≐ qadd (cell F0 i j) (cell F1 i j) := by
  have hK1 := (cellc (kron (matId two) F0 two two W W)
      (by ipra_ring : Γ ⊢[PRAAx] W * one + i ≐ W + i) (by ipra_ring : Γ ⊢[PRAAx] W * one + j ≐ W + j)).eqSymm.eqTrans
    ((kron_read (matId two) F0 two two W W one i one j l12 hi l12 hj).eqTrans
      ((qmul_congr ((matId_at two one one l12 l12).eqTrans (delta_equal one one (.eqRefl one))) (.eqRefl (cell F0 i j))).eqTrans
        (qmul_one_left (canonical_at hF0 hi hj))))
  have hK2 := (cellc (kron omegaBlock F1 two two W W)
      (by ipra_ring : Γ ⊢[PRAAx] W * one + i ≐ W + i) (by ipra_ring : Γ ⊢[PRAAx] W * one + j ≐ W + j)).eqSymm.eqTrans
    ((kron_read omegaBlock F1 two two W W one i one j l12 hi l12 hj).eqTrans
      ((qmul_congr omegaBlock11 (.eqRefl (cell F1 i j))).eqTrans (qmul_one_left (canonical_at hF1 hi hj))))
  exact (matAdd_at _ _ _ _ (W + i) (W + j) (lt_two_mul_right hi) (lt_two_mul_right hj)).eqTrans
    (qadd_congr hK1 hK2)

theorem codedRealify_congr {F0 F0' F1 F1' W : PTm n}
    (h0 : Γ ⊢[PRAAx] same F0 F0' W W) (h1 : Γ ⊢[PRAAx] same F1 F1' W W) :
    Γ ⊢[PRAAx] same (codedRealify F0 F1 W) (codedRealify F0' F1' W) (two * W) (two * W) :=
  matAdd_congr
    (kron_same_of_same (same_refl (matId two) two two) h0)
    (kron_same_of_same (same_refl omegaBlock two two) h1)

theorem codedRealify_inj {F0 F1 G0 G1 W : PTm n}
    (hF0 : Γ ⊢[PRAAx] canonicalCells F0 W W) (hF1 : Γ ⊢[PRAAx] canonicalCells F1 W W)
    (hG0 : Γ ⊢[PRAAx] canonicalCells G0 W W) (hG1 : Γ ⊢[PRAAx] canonicalCells G1 W W)
    (h : Γ ⊢[PRAAx] same (codedRealify F0 F1 W) (codedRealify G0 G1 W) (two * W) (two * W)) :
    Γ ⊢[PRAAx] same F0 G0 W W ⋏ same F1 G1 W W := by
  refine .andI ?_ ?_
  · unfold same row
    ipra_enter [hi, hj] with [hF0, hG0, h]
      using [subst_cell, subst_canonicalCells, subst_codedRealify, subst_same, PTm.subst_mul]
    exact (codedRealify_block00 hF0 hi hj).eqSymm.eqTrans
      ((read h (lt_two_mul_left hi) (lt_two_mul_left hj)).eqTrans (codedRealify_block00 hG0 hi hj))
  · unfold same row
    ipra_enter [hi, hj] with [hF1, hG1, h]
      using [subst_cell, subst_canonicalCells, subst_codedRealify, subst_same, PTm.subst_mul]
    exact (codedRealify_block10 hF1 hi hj).eqSymm.eqTrans
      ((read h (lt_two_mul_right hi) (lt_two_mul_left hj)).eqTrans (codedRealify_block10 hG1 hi hj))

theorem codedRealify_commute_omegaMat {F0 F1 W : PTm n}
    (hF0 : Γ ⊢[PRAAx] canonicalCells F0 W W) (hF1 : Γ ⊢[PRAAx] canonicalCells F1 W W) :
    Γ ⊢[PRAAx]
      same (rightMap (codedRealify F0 F1 W) (omegaMat W) (two * W) (two * W) (two * W))
        (rightMap (omegaMat W) (codedRealify F0 F1 W) (two * W) (two * W) (two * W)) (two * W) (two * W) := by
  have h1 := chain (rightMap_add_left (Γ := Γ) (kron (matId two) F0 two two W W) (kron omegaBlock F1 two two W W)
      (omegaMat W) (two * W) (two * W) (two * W))
    (matAdd_congr
      (chain (rightMap_kron (matId two) F0 omegaBlock (matId W) two W)
        (kron_same_of_same (rightMap_id_left omegaBlock two two omegaBlock_canonical)
          (rightMap_id_right F0 W W hF0)))
      (chain (rightMap_kron omegaBlock F1 omegaBlock (matId W) two W)
        (kron_same_of_same (same_refl (rightMap omegaBlock omegaBlock two two two) two two)
          (rightMap_id_right F1 W W hF1))))
  have h2 := chain (rightMap_add_right (Γ := Γ) (omegaMat W)
      (kron (matId two) F0 two two W W) (kron omegaBlock F1 two two W W) (two * W) (two * W) (two * W))
    (matAdd_congr
      (chain (rightMap_kron omegaBlock (matId W) (matId two) F0 two W)
        (kron_same_of_same (rightMap_id_right omegaBlock two two omegaBlock_canonical)
          (rightMap_id_left F0 W W hF0)))
      (chain (rightMap_kron omegaBlock (matId W) omegaBlock F1 two W)
        (kron_same_of_same (same_refl (rightMap omegaBlock omegaBlock two two two) two two)
          (rightMap_id_left F1 W W hF1))))
  exact chain h1 (flip h2)

private theorem sum_col0_right_split (A B W r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (two * W)) (hj : Γ ⊢[PRAAx] lt j (two * W)) :
    Γ ⊢[PRAAx]
      cell (rightMap A B (two * W) (two * W) (two * W)) r j ≐
        qadd
          (GaussianRationalFiniteSum.sum scalarBody W (scalarData A B r j))
          (GaussianRationalFiniteSum.sum (offB scalarBody) W (pairT W (scalarData A B r j))) :=
  (right_map_cell A B (two * W) (two * W) (two * W) r j hr hj).eqTrans
    ((GaussianRationalFiniteSum.sum_index_congr scalarBody
        (by ipra_ring : Γ ⊢[PRAAx] two * W ≐ W + W) (.eqRefl _)).eqTrans
      (GaussianRationalMatrixFiniteSums.sum_split scalarBody W W (scalarData A B r j)))

private def deltaColOffsetBody : PTm 2 :=
  cell (fstT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (var 1) + var 0)

private def deltaRowDirectBody : PTm 2 :=
  cell (fstT (var 1)) (var 0) (sndT (var 1))

private def deltaRowOffsetBody : PTm 2 :=
  cell (fstT (fstT (var 1))) (sndT (fstT (var 1)) + var 0) (sndT (var 1))

private theorem deltaColOffsetBody_at (U r W k : PTm n) :
    Γ ⊢[PRAAx] inst2 deltaColOffsetBody k (pairT (pairT U r) W) ≐ cell U r (W + k) := by
  simp only [deltaColOffsetBody, inst2, subst_cell, subst_fstT, subst_sndT, PTm.subst_add, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact cell_congr ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
    ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)) (congrAdd (snd_pair _ _) (.eqRefl _))

private theorem deltaRowDirectBody_at (U j k : PTm n) :
    Γ ⊢[PRAAx] inst2 deltaRowDirectBody k (pairT U j) ≐ cell U k j := by
  simp only [deltaRowDirectBody, inst2, subst_cell, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact cell_congr (fst_pair _ _) (.eqRefl _) (snd_pair _ _)

private theorem deltaRowOffsetBody_at (U W j k : PTm n) :
    Γ ⊢[PRAAx] inst2 deltaRowOffsetBody k (pairT (pairT U W) j) ≐ cell U (W + k) j := by
  simp only [deltaRowOffsetBody, inst2, subst_cell, subst_fstT, subst_sndT, PTm.subst_add, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact cell_congr ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
    (congrAdd ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)) (.eqRefl _)) (snd_pair _ _)

private theorem sum_U_omegaMat_zero_left (U W r j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody W (scalarData U (omegaMat W) r j) ≐ qzero := by
  refine sum_zero_of_terms scalarBody W (scalarData U (omegaMat W) r j) ?_
  unfold zeroTerms
  ipra_enter [hk] with [hj] using [subst_scalarData, subst_omegaMat, subst_qzero]
  let W' := Syn.shift W
  let U' := Syn.shift U
  let r' := Syn.shift r
  let j' := Syn.shift j
  have hOm := (cellc (omegaMat W') (mul_zero_add W' (var 0)) (mul_zero_add W' j')).eqSymm.eqTrans
    ((kron_read omegaBlock (matId W') two two W' W' zero (var 0) zero j' l02 hk l02 hj).eqTrans
      ((qmul_congr omegaBlock00 (.eqRefl _)).eqTrans (qmul_zero_left _)))
  exact (scalar_body_at U' (omegaMat W') r' j' (var 0)).eqTrans
    ((qmul_congr (.eqRefl _) hOm).eqTrans (qmul_zero_right _))

private theorem sum_U_omegaMat_right (U W r j : PTm n)
    (hU : Γ ⊢[PRAAx] canonicalCells U (two * W) (two * W))
    (hr : Γ ⊢[PRAAx] lt r (two * W)) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx]
      GaussianRationalFiniteSum.sum (offB scalarBody) W (pairT W (scalarData U (omegaMat W) r j)) ≐
        cell U r (W + j) := by
  have hEqSum : Γ ⊢[PRAAx]
      GaussianRationalFiniteSum.sum (offB scalarBody) W (pairT W (scalarData U (omegaMat W) r j)) ≐
        deltaSum deltaColOffsetBody W j (pairT (pairT U r) W) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hk] with [hj] using [subst_scalarData, subst_omegaMat, subst_pairT]
    let U' := Syn.shift U
    let W' := Syn.shift W
    let r' := Syn.shift r
    let j' := Syn.shift j
    have hOm := (cellc (omegaMat W') (mul_one_add W' (var 0)) (mul_zero_add W' j')).eqSymm.eqTrans
      ((kron_read omegaBlock (matId W') two two W' W' one (var 0) zero j' l12 hk l02 hj).eqTrans
        ((qmul_congr omegaBlock10 (matId_at W' (var 0) j' hk hj)).eqTrans
          (qmul_one_left (delta_canonical (var 0) j'))))
    exact (GaussianRationalFiniteProduct.offset_at scalarBody W' (var 0) (scalarData U' (omegaMat W') r' j')).eqTrans
      ((scalar_body_at U' (omegaMat W') r' j' (W' + var 0)).eqTrans
        ((qmul_congr (.eqRefl _) hOm).eqTrans
          ((qmul_commutative _ _).eqTrans
            ((delta_body_at deltaColOffsetBody j' (var 0) (pairT (pairT U' r') W')).eqTrans
              (qmul_congr (delta_symm j' (var 0)) (deltaColOffsetBody_at U' r' W' (var 0)))).eqSymm)))
  have hCan := canonical_congr (deltaColOffsetBody_at U r W j)
    (canonical_at hU hr (lt_two_mul_right hj))
  exact hEqSum.eqTrans
    ((sum_delta_canonical deltaColOffsetBody W j (pairT (pairT U r) W) hj hCan).eqTrans
      (deltaColOffsetBody_at U r W j))

private theorem rightMap_U_omegaMat_col0 (U W r j : PTm n)
    (hU : Γ ⊢[PRAAx] canonicalCells U (two * W) (two * W))
    (hr : Γ ⊢[PRAAx] lt r (two * W)) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] cell (rightMap U (omegaMat W) (two * W) (two * W) (two * W)) r j ≐ cell U r (W + j) :=
  (sum_col0_right_split U (omegaMat W) W r j hr (lt_two_mul_left hj)).eqTrans
    ((qadd_congr (sum_U_omegaMat_zero_left U W r j hj) (sum_U_omegaMat_right U W r j hU hr hj)).eqTrans
      (qadd_zero_left (canonical_at hU hr (lt_two_mul_right hj))))

private theorem sum_omegaMat_row0_zero_left (U W i j : PTm n) (hi : Γ ⊢[PRAAx] lt i W) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody W (scalarData (omegaMat W) U i j) ≐ qzero := by
  refine sum_zero_of_terms scalarBody W (scalarData (omegaMat W) U i j) ?_
  unfold zeroTerms
  ipra_enter [hk] with [hi] using [subst_scalarData, subst_omegaMat, subst_qzero]
  let W' := Syn.shift W
  let i' := Syn.shift i
  let j' := Syn.shift j
  let U' := Syn.shift U
  have hOm := (cellc (omegaMat W') (mul_zero_add W' i') (mul_zero_add W' (var 0))).eqSymm.eqTrans
    ((kron_read omegaBlock (matId W') two two W' W' zero i' zero (var 0) l02 hi l02 hk).eqTrans
      ((qmul_congr omegaBlock00 (.eqRefl _)).eqTrans (qmul_zero_left _)))
  exact (scalar_body_at (omegaMat W') U' i' j' (var 0)).eqTrans
    ((qmul_congr hOm (.eqRefl _)).eqTrans (qmul_zero_left _))

private theorem sum_omegaMat_row1_left (U W i j : PTm n)
    (hU : Γ ⊢[PRAAx] canonicalCells U (two * W) (two * W))
    (hi : Γ ⊢[PRAAx] lt i W) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody W (scalarData (omegaMat W) U (W + i) j) ≐ cell U i j := by
  have hEq : Γ ⊢[PRAAx]
      GaussianRationalFiniteSum.sum scalarBody W (scalarData (omegaMat W) U (W + i) j) ≐
        deltaSum deltaRowDirectBody W i (pairT U j) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hk] with [hi] using [subst_scalarData, subst_omegaMat, subst_pairT, PTm.subst_add]
    let U' := Syn.shift U
    let W' := Syn.shift W
    let i' := Syn.shift i
    let j' := Syn.shift j
    have hOm := (cellc (omegaMat W') (mul_one_add W' i') (mul_zero_add W' (var 0))).eqSymm.eqTrans
      ((kron_read omegaBlock (matId W') two two W' W' one i' zero (var 0) l12 hi l02 hk).eqTrans
        ((qmul_congr omegaBlock10 (matId_at W' i' (var 0) hi hk)).eqTrans
          (qmul_one_left (delta_canonical i' (var 0)))))
    exact (scalar_body_at (omegaMat W') U' (W' + i') j' (var 0)).eqTrans
      ((qmul_congr hOm (.eqRefl _)).eqTrans
        ((delta_body_at deltaRowDirectBody i' (var 0) (pairT U' j')).eqTrans
          (qmul_congr (.eqRefl _) (deltaRowDirectBody_at U' j' (var 0)))).eqSymm)
  have hCan := canonical_congr (deltaRowDirectBody_at U j i)
    (canonical_at hU (lt_two_mul_left hi) (lt_two_mul_left hj))
  exact hEq.eqTrans ((sum_delta_canonical deltaRowDirectBody W i (pairT U j) hi hCan).eqTrans
    (deltaRowDirectBody_at U j i))

private theorem sum_omegaMat_row0_right (U W i j : PTm n)
    (hU : Γ ⊢[PRAAx] canonicalCells U (two * W) (two * W))
    (hi : Γ ⊢[PRAAx] lt i W) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx]
      GaussianRationalFiniteSum.sum (offB scalarBody) W (pairT W (scalarData (omegaMat W) U i j)) ≐
        qmul (qnegative (naturalPoint (num 2310))) (cell U (W + i) j) := by
  have hEq : Γ ⊢[PRAAx]
      GaussianRationalFiniteSum.sum (offB scalarBody) W (pairT W (scalarData (omegaMat W) U i j)) ≐
        GaussianRationalFiniteSum.sum
          (GaussianRationalFiniteSum.multiplyBody
            (GaussianRationalMatrixFiniteSums.deltaBody deltaRowOffsetBody)) W
          (pairT (qnegative (naturalPoint (num 2310))) (pairT i (pairT (pairT U W) j))) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hk] with [hi]
      using [subst_scalarData, subst_omegaMat, subst_pairT, PTm.subst_add,
        subst_qnegative, subst_naturalPoint, PTm.subst_num]
    let U' := Syn.shift U
    let W' := Syn.shift W
    let i' := Syn.shift i
    let j' := Syn.shift j
    let c' : PTm (n + 1) := qnegative (naturalPoint (num 2310))
    have hOm := (cellc (omegaMat W') (mul_zero_add W' i') (mul_one_add W' (var 0))).eqSymm.eqTrans
      ((kron_read omegaBlock (matId W') two two W' W' zero i' one (var 0) l02 hi l12 hk).eqTrans
        (qmul_congr omegaBlock01 (matId_at W' i' (var 0) hi hk)))
    exact (GaussianRationalFiniteProduct.offset_at scalarBody W' (var 0) (scalarData (omegaMat W') U' i' j')).eqTrans
      ((scalar_body_at (omegaMat W') U' i' j' (W' + var 0)).eqTrans
        ((qmul_congr hOm (deltaRowOffsetBody_at U' W' j' (var 0)).eqSymm).eqTrans
          ((qmul_associative _ _ _).eqTrans
            ((qmul_congr (.eqRefl _) (delta_body_at deltaRowOffsetBody i' (var 0) (pairT (pairT U' W') j')).eqSymm).eqTrans
              (GaussianRationalFiniteSum.multiply_body_at
                  (GaussianRationalMatrixFiniteSums.deltaBody deltaRowOffsetBody) c' (var 0)
                  (pairT i' (pairT (pairT U' W') j'))).eqSymm))))
  have hCan := canonical_congr (deltaRowOffsetBody_at U W j i)
    (canonical_at hU (lt_two_mul_right hi) (lt_two_mul_left hj))
  have hMul := GaussianRationalFiniteSum.sum_multiply (Γ := Γ)
    (GaussianRationalMatrixFiniteSums.deltaBody deltaRowOffsetBody)
    (qnegative (naturalPoint (num 2310))) W (pairT i (pairT (pairT U W) j))
  have hSel := sum_delta_canonical deltaRowOffsetBody W i (pairT (pairT U W) j) hi hCan
  exact hEq.eqTrans (hMul.eqTrans (qmul_congr (.eqRefl _) (hSel.eqTrans (deltaRowOffsetBody_at U W j i))))

private theorem sum_omegaMat_row1_right (U W i j : PTm n)
    (hU : Γ ⊢[PRAAx] canonicalCells U (two * W) (two * W))
    (hi : Γ ⊢[PRAAx] lt i W) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx]
      GaussianRationalFiniteSum.sum (offB scalarBody) W (pairT W (scalarData (omegaMat W) U (W + i) j)) ≐
        cell U (W + i) j := by
  have hEq : Γ ⊢[PRAAx]
      GaussianRationalFiniteSum.sum (offB scalarBody) W (pairT W (scalarData (omegaMat W) U (W + i) j)) ≐
        deltaSum deltaRowOffsetBody W i (pairT (pairT U W) j) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hk] with [hi] using [subst_scalarData, subst_omegaMat, subst_pairT, PTm.subst_add]
    let U' := Syn.shift U
    let W' := Syn.shift W
    let i' := Syn.shift i
    let j' := Syn.shift j
    have hOm := (cellc (omegaMat W') (mul_one_add W' i') (mul_one_add W' (var 0))).eqSymm.eqTrans
      ((kron_read omegaBlock (matId W') two two W' W' one i' one (var 0) l12 hi l12 hk).eqTrans
        ((qmul_congr omegaBlock11 (matId_at W' i' (var 0) hi hk)).eqTrans
          (qmul_one_left (delta_canonical i' (var 0)))))
    exact (GaussianRationalFiniteProduct.offset_at scalarBody W' (var 0)
        (scalarData (omegaMat W') U' (W' + i') j')).eqTrans
      ((scalar_body_at (omegaMat W') U' (W' + i') j' (W' + var 0)).eqTrans
        ((qmul_congr hOm (.eqRefl _)).eqTrans
          ((delta_body_at deltaRowOffsetBody i' (var 0) (pairT (pairT U' W') j')).eqTrans
            (qmul_congr (.eqRefl _) (deltaRowOffsetBody_at U' W' j' (var 0)))).eqSymm))
  have hCan := canonical_congr (deltaRowOffsetBody_at U W j i)
    (canonical_at hU (lt_two_mul_right hi) (lt_two_mul_left hj))
  exact hEq.eqTrans
    ((sum_delta_canonical deltaRowOffsetBody W i (pairT (pairT U W) j) hi hCan).eqTrans
      (deltaRowOffsetBody_at U W j i))

private theorem rightMap_omegaMat_U_block00 (U W i j : PTm n)
    (hU : Γ ⊢[PRAAx] canonicalCells U (two * W) (two * W))
    (hi : Γ ⊢[PRAAx] lt i W) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx]
      cell (rightMap (omegaMat W) U (two * W) (two * W) (two * W)) i j ≐
        qmul (qnegative (naturalPoint (num 2310))) (cell U (W + i) j) :=
  (sum_col0_right_split (omegaMat W) U W i j (lt_two_mul_left hi) (lt_two_mul_left hj)).eqTrans
    ((qadd_congr (sum_omegaMat_row0_zero_left U W i j hi) (sum_omegaMat_row0_right U W i j hU hi hj)).eqTrans
      (qadd_zero_left (qmul_canonical _ _)))

private theorem rightMap_omegaMat_U_block10 (U W i j : PTm n)
    (hU : Γ ⊢[PRAAx] canonicalCells U (two * W) (two * W))
    (hi : Γ ⊢[PRAAx] lt i W) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx]
      cell (rightMap (omegaMat W) U (two * W) (two * W) (two * W)) (W + i) j ≐
        qadd (cell U i j) (cell U (W + i) j) :=
  (sum_col0_right_split (omegaMat W) U W (W + i) j (lt_two_mul_right hi) (lt_two_mul_left hj)).eqTrans
    (qadd_congr (sum_omegaMat_row1_left U W i j hU hi hj) (sum_omegaMat_row1_right U W i j hU hi hj))

theorem codedRealify_of_commute_omegaMat {U W : PTm n}
    (hU : Γ ⊢[PRAAx] canonicalCells U (two * W) (two * W))
    (hComm : Γ ⊢[PRAAx]
      same (rightMap U (omegaMat W) (two * W) (two * W) (two * W))
        (rightMap (omegaMat W) U (two * W) (two * W) (two * W)) (two * W) (two * W)) :
    Γ ⊢[PRAAx] same U (codedRealify (unrealify0 U W) (unrealify1 U W) W) (two * W) (two * W) := by
  have hF0 := unrealify0_canonical hU
  have hF1 := unrealify1_canonical hU
  refine same_two_blocks ?_ ?_ ?_ ?_
  · unfold blockEq00
    ipra_enter [hi, hj] with [hF0]
      using [subst_cell, subst_canonicalCells, subst_codedRealify, subst_unrealify0, subst_unrealify1]
    exact (unrealify0_at _ _ _ _ hi hj).eqSymm.eqTrans (codedRealify_block00 hF0 hi hj).eqSymm
  · unfold blockEq01
    ipra_enter [hi, hj] with [hU, hComm] using [subst_cell, subst_canonicalCells, subst_codedRealify,
        subst_unrealify0, subst_unrealify1, subst_same, subst_rightMap, subst_omegaMat, PTm.subst_mul, PTm.subst_add]
    let U' := Syn.shift (Syn.shift U)
    let W' := Syn.shift (Syn.shift W)
    let F0' := unrealify0 U' W'
    let F1' := unrealify1 U' W'
    have hStep := (rightMap_U_omegaMat_col0 U' W' (var 1) (var 0) hU (lt_two_mul_left hi) hj).eqSymm.eqTrans
      ((read hComm (lt_two_mul_left hi) (lt_two_mul_left hj)).eqTrans
        (rightMap_omegaMat_U_block00 U' W' (var 1) (var 0) hU hi hj))
    exact hStep.eqTrans
      ((qmul_congr (.eqRefl _) (unrealify1_at U' W' (var 1) (var 0) hi hj).eqSymm).eqTrans
        (codedRealify_block01 (F0 := F0') hi hj).eqSymm)
  · unfold blockEq10
    ipra_enter [hi, hj] with [hF1]
      using [subst_cell, subst_canonicalCells, subst_codedRealify, subst_unrealify0, subst_unrealify1, PTm.subst_add]
    exact (unrealify1_at _ _ _ _ hi hj).eqSymm.eqTrans (codedRealify_block10 hF1 hi hj).eqSymm
  · unfold blockEq11
    ipra_enter [hi, hj] with [hU, hF0, hF1, hComm]
      using [subst_cell, subst_canonicalCells, subst_codedRealify, subst_unrealify0, subst_unrealify1,
        subst_same, subst_rightMap, subst_omegaMat, PTm.subst_mul, PTm.subst_add]
    let U' := Syn.shift (Syn.shift U)
    let W' := Syn.shift (Syn.shift W)
    let F0' := unrealify0 U' W'
    let F1' := unrealify1 U' W'
    have hStep := (rightMap_U_omegaMat_col0 U' W' (W' + var 1) (var 0) hU (lt_two_mul_right hi) hj).eqSymm.eqTrans
      ((read hComm (lt_two_mul_right hi) (lt_two_mul_left hj)).eqTrans
        (rightMap_omegaMat_U_block10 U' W' (var 1) (var 0) hU hi hj))
    exact hStep.eqTrans
      ((qadd_congr (unrealify0_at U' W' (var 1) (var 0) hi hj).eqSymm
          (unrealify1_at U' W' (var 1) (var 0) hi hj).eqSymm).eqTrans
        (codedRealify_block11 hF0 hF1 hi hj).eqSymm)

def okMul0 (F0 F1 G0 G1 W : PTm n) : PTm n :=
  matSub (rightMap F0 G0 W W W) (matScale (naturalPoint (num 2310)) (rightMap F1 G1 W W W) W W) W W

def okMul1 (F0 F1 G0 G1 W : PTm n) : PTm n :=
  matAdd (matAdd (rightMap F0 G1 W W W) (rightMap F1 G0 W W W) W W) (rightMap F1 G1 W W W) W W

def okAdj0 (F0 F1 W : PTm n) : PTm n :=
  matAdd (adjoint F0 W W) (adjoint F1 W W) W W

def okAdj1 (_F0 F1 W : PTm n) : PTm n :=
  matScale (qnegative qone) (adjoint F1 W W) W W

def okPull0 (H0 H1 F0 F1 W : PTm n) : PTm n :=
  okMul0 (okAdj0 F0 F1 W) (okAdj1 F0 F1 W) (okMul0 H0 H1 F0 F1 W) (okMul1 H0 H1 F0 F1 W) W

def okPull1 (H0 H1 F0 F1 W : PTm n) : PTm n :=
  okMul1 (okAdj0 F0 F1 W) (okAdj1 F0 F1 W) (okMul0 H0 H1 F0 F1 W) (okMul1 H0 H1 F0 F1 W) W

ipra_subst okMul0 [subst_matSub, subst_matScale, subst_rightMap, subst_naturalPoint, PTm.subst_num]
ipra_subst okMul1 [subst_matAdd, subst_rightMap]
ipra_subst okAdj0 [subst_matAdd, subst_adjoint]
ipra_subst okAdj1 [subst_matScale, subst_adjoint, subst_qnegative, subst_qone]
ipra_subst okPull0 [subst_okMul0, subst_okMul1, subst_okAdj0, subst_okAdj1]
ipra_subst okPull1 [subst_okMul0, subst_okMul1, subst_okAdj0, subst_okAdj1]

theorem okMul0_canonical (F0 F1 G0 G1 W : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (okMul0 F0 F1 G0 G1 W) W W :=
  matSub_canonical _ _ W W

theorem okMul1_canonical (F0 F1 G0 G1 W : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (okMul1 F0 F1 G0 G1 W) W W :=
  matAdd_canonical _ _ W W

theorem okAdj0_canonical (F0 F1 W : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (okAdj0 F0 F1 W) W W :=
  matAdd_canonical _ _ W W

theorem okAdj1_canonical (F0 F1 W : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (okAdj1 F0 F1 W) W W :=
  matScale_canonical _ _ W W

theorem okPull0_canonical (H0 H1 F0 F1 W : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (okPull0 H0 H1 F0 F1 W) W W :=
  okMul0_canonical _ _ _ _ W

theorem okPull1_canonical (H0 H1 F0 F1 W : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (okPull1 H0 H1 F0 F1 W) W W :=
  okMul1_canonical _ _ _ _ W

private theorem mat_rearrange_mul (T1 T2 T3 T4 T5 M N : PTm n) :
    Γ ⊢[PRAAx]
      same (matAdd (matAdd T1 T2 M N) (matAdd T3 (matSub T4 T5 M N) M N) M N)
        (matAdd (matSub T1 T5 M N) (matAdd (matAdd T2 T3 M N) T4 M N) M N) M N := by
  unfold same row
  ipra_enter [hi, hj] using [subst_matAdd, subst_matSub]
  refine ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans
      (qadd_congr (matAdd_at _ _ _ _ _ _ hi hj)
        ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans (qadd_congr (.eqRefl _) (matSub_at _ _ _ _ _ _ hi hj))))).eqTrans
    (Prf.eqTrans ?_ ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans
      (qadd_congr (matSub_at _ _ _ _ _ _ hi hj)
        ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans (qadd_congr (matAdd_at _ _ _ _ _ _ hi hj) (.eqRefl _))))).eqSymm)
  ipra_gauss_eq

private theorem mat_rearrange_adj (A B C M N : PTm n) :
    Γ ⊢[PRAAx]
      same (matAdd A (matSub B C M N) M N)
        (matAdd (matAdd A B M N) (matScale (qnegative qone) C M N) M N) M N := by
  unfold same row
  ipra_enter [hi, hj] using [subst_matAdd, subst_matSub, subst_matScale, subst_qnegative, subst_qone]
  refine ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans
      (qadd_congr (.eqRefl _) (matSub_at _ _ _ _ _ _ hi hj))).eqTrans
    (Prf.eqTrans ?_ ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans
      (qadd_congr (matAdd_at _ _ _ _ _ _ hi hj) (matScale_at _ _ _ _ _ _ hi hj))).eqSymm)
  ipra_gauss_eq

theorem codedRealify_mul (F0 F1 G0 G1 W : PTm n) :
    Γ ⊢[PRAAx]
      same (rightMap (codedRealify F0 F1 W) (codedRealify G0 G1 W) (two * W) (two * W) (two * W))
        (codedRealify (okMul0 F0 F1 G0 G1 W) (okMul1 F0 F1 G0 G1 W) W) (two * W) (two * W) := by
  let I2 : PTm n := matId two
  let K00 := kron I2 (rightMap F0 G0 W W W) two two W W
  let K10 := kron omegaBlock (rightMap F1 G0 W W W) two two W W
  let K01 := kron omegaBlock (rightMap F0 G1 W W W) two two W W
  let K11 := kron omegaBlock (rightMap F1 G1 W W W) two two W W
  let KS := kron I2 (matScale (naturalPoint (num 2310)) (rightMap F1 G1 W W W) W W) two two W W
  have h00 := chain (rightMap_kron (Γ := Γ) I2 F0 I2 G0 two W)
    (kron_same_of_same (rightMap_id_left I2 two two (matId_canonical two))
      (same_refl (rightMap F0 G0 W W W) W W))
  have h10 := chain (rightMap_kron (Γ := Γ) omegaBlock F1 I2 G0 two W)
    (kron_same_of_same (rightMap_id_right omegaBlock two two omegaBlock_canonical)
      (same_refl (rightMap F1 G0 W W W) W W))
  have h01 := chain (rightMap_kron (Γ := Γ) I2 F0 omegaBlock G1 two W)
    (kron_same_of_same (rightMap_id_left omegaBlock two two omegaBlock_canonical)
      (same_refl (rightMap F0 G1 W W W) W W))
  have h11 := chain (rightMap_kron (Γ := Γ) omegaBlock F1 omegaBlock G1 two W)
    (chain (kron_same_of_same omegaBlock_sq_eq (same_refl (rightMap F1 G1 W W W) W W))
      (chain (flip (matSub_kron_left omegaBlock (matScale (naturalPoint (num 2310)) I2 two two)
          (rightMap F1 G1 W W W) two W))
        (matSub_congr (same_refl K11 (two * W) (two * W))
          (chain (flip (matScale_kron_left (naturalPoint (num 2310)) I2 (rightMap F1 G1 W W W) two W))
            (matScale_kron_right (naturalPoint (num 2310)) I2 (rightMap F1 G1 W W W) two W)))))
  have hL := chain (rightMap_add_left (Γ := Γ) (kron I2 F0 two two W W) (kron omegaBlock F1 two two W W)
      (codedRealify G0 G1 W) (two * W) (two * W) (two * W))
    (chain (matAdd_congr
        (chain (rightMap_add_right (kron I2 F0 two two W W) (kron I2 G0 two two W W) (kron omegaBlock G1 two two W W)
            (two * W) (two * W) (two * W)) (matAdd_congr h00 h01))
        (chain (rightMap_add_right (kron omegaBlock F1 two two W W) (kron I2 G0 two two W W) (kron omegaBlock G1 two two W W)
            (two * W) (two * W) (two * W)) (matAdd_congr h10 h11)))
      (mat_rearrange_mul K00 K01 K10 K11 KS (two * W) (two * W)))
  have hR := matAdd_congr
    (flip (matSub_kron_right (Γ := Γ) I2 (rightMap F0 G0 W W W)
      (matScale (naturalPoint (num 2310)) (rightMap F1 G1 W W W) W W) two W))
    (chain (flip (matAdd_kron_right omegaBlock (matAdd (rightMap F0 G1 W W W) (rightMap F1 G0 W W W) W W)
        (rightMap F1 G1 W W W) two W))
      (matAdd_congr (flip (matAdd_kron_right omegaBlock (rightMap F0 G1 W W W) (rightMap F1 G0 W W W) two W))
        (same_refl K11 (two * W) (two * W))))
  exact chain hL (flip hR)

theorem adjoint_codedRealify_mul_blockId {F0 F1 W : PTm n} :
    Γ ⊢[PRAAx]
      same (rightMap (adjoint (codedRealify F0 F1 W) (two * W) (two * W)) (blockIdMat W) (two * W) (two * W) (two * W))
        (rightMap (blockIdMat W) (codedRealify (okAdj0 F0 F1 W) (okAdj1 F0 F1 W) W) (two * W) (two * W) (two * W))
        (two * W) (two * W) := by
  let I2 : PTm n := matId two
  let F0s := adjoint F0 W W
  let F1s := adjoint F1 W W
  have hAdj := chain (adjoint_add (Γ := Γ) (kron I2 F0 two two W W) (kron omegaBlock F1 two two W W) (two * W) (two * W))
    (matAdd_congr
      (chain (adjoint_kron I2 F0 two W) (kron_same_of_same (adjoint_id two) (same_refl F0s W W)))
      (adjoint_kron omegaBlock F1 two W))
  have hL := chain (post (Γ := Γ) (blockIdMat W) (two * W) hAdj)
    (chain (rightMap_add_left (kron I2 F0s two two W W) (kron (adjoint omegaBlock two two) F1s two two W W)
        (blockIdMat W) (two * W) (two * W) (two * W))
      (matAdd_congr
        (chain (rightMap_kron I2 F0s block (matId W) two W)
          (kron_same_of_same
            (rightMap_id_left block two two (canonical_of_same (flip self_adjoint_block) (adjoint_canonical block two two)))
            (rightMap_id_right F0s W W (adjoint_canonical F0 W W))))
        (chain (rightMap_kron (adjoint omegaBlock two two) F1s block (matId W) two W)
          (chain (kron_same_of_same block_omega_adjoint (rightMap_id_right F1s W W (adjoint_canonical F1 W W)))
            (chain (kron_same_of_same (pre block two (flip omegaBlock_sub_id)) (same_refl F1s W W))
              (chain (kron_same_of_same (rightMap_sub_right block I2 omegaBlock two two two) (same_refl F1s W W))
                (chain (kron_same_of_same (matSub_congr (rightMap_id_right block two two
                    (canonical_of_same (flip self_adjoint_block) (adjoint_canonical block two two)))
                  (same_refl (rightMap block omegaBlock two two two) two two)) (same_refl F1s W W))
                  (flip (matSub_kron_left block (rightMap block omegaBlock two two two) F1s two W)))))))))
  have hR := chain (rightMap_add_right (Γ := Γ) (blockIdMat W)
      (kron I2 (okAdj0 F0 F1 W) two two W W) (kron omegaBlock (okAdj1 F0 F1 W) two two W W)
      (two * W) (two * W) (two * W))
    (matAdd_congr
      (chain (rightMap_kron block (matId W) I2 (okAdj0 F0 F1 W) two W)
        (chain (kron_same_of_same (rightMap_id_right block two two
            (canonical_of_same (flip self_adjoint_block) (adjoint_canonical block two two)))
          (rightMap_id_left (okAdj0 F0 F1 W) W W (okAdj0_canonical F0 F1 W)))
          (flip (matAdd_kron_right block F0s F1s two W))))
      (chain (rightMap_kron block (matId W) omegaBlock (okAdj1 F0 F1 W) two W)
        (chain (kron_same_of_same (same_refl (rightMap block omegaBlock two two two) two two)
            (rightMap_id_left (okAdj1 F0 F1 W) W W (okAdj1_canonical F0 F1 W)))
          (flip (matScale_kron_right (qnegative qone) (rightMap block omegaBlock two two two) F1s two W)))))
  exact chain hL (chain (mat_rearrange_adj (kron block F0s two two W W) (kron block F1s two two W W)
    (kron (rightMap block omegaBlock two two two) F1s two two W W) (two * W) (two * W)) (flip hR))

end OrderLinearity

/-! ## Section 4: Variable-Rank Trace Form Classification & Tower Specializations -/

section TraceFamilyClassification

def codedTraceForm (H0 H1 W : PTm n) : PTm n :=
  rightMap (blockIdMat W) (codedRealify H0 H1 W) (two * W) (two * W) (two * W)

ipra_subst codedTraceForm [subst_rightMap, subst_blockIdMat, subst_codedRealify, PTm.subst_mul]

theorem codedTraceForm_canonical (H0 H1 W : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (codedTraceForm H0 H1 W) (two * W) (two * W) :=
  rightMap_canonical _ _ _ _ _

theorem codedTraceForm_zero_part (C W : PTm n) (hC : Γ ⊢[PRAAx] canonicalCells C W W) :
    Γ ⊢[PRAAx]
      same (codedTraceForm C (matZero W W) W) (kron block C two two W W) (two * W) (two * W) := by
  have hZero : Γ ⊢[PRAAx]
      same (codedRealify C (matZero W W) W) (kron (matId two) C two two W W) (two * W) (two * W) :=
    chain (matAdd_congr (same_refl _ (two * W) (two * W)) (kron_matZero_right omegaBlock two W))
      (matAdd_zero_right (kron_canonical (matId two) C two two W W))
  exact chain (pre (blockIdMat W) (two * W) hZero)
    (chain (rightMap_kron block (matId W) (matId two) C two W)
      (kron_same_of_same
        (rightMap_id_right block two two
          (canonical_of_same (flip self_adjoint_block) (adjoint_canonical block two two)))
        (rightMap_id_left C W W hC)))

theorem codedTraceForm_pull (H0 H1 F0 F1 W : PTm n) :
    Γ ⊢[PRAAx]
      same (pull (codedTraceForm H0 H1 W) (codedRealify F0 F1 W) (two * W))
        (codedTraceForm (okPull0 H0 H1 F0 F1 W) (okPull1 H0 H1 F0 F1 W) W) (two * W) (two * W) := by
  let B := blockIdMat W
  let G := codedRealify H0 H1 W
  let U := codedRealify F0 F1 W
  let V := codedRealify (okAdj0 F0 F1 W) (okAdj1 F0 F1 W) W
  let N := two * W
  have p1 : Γ ⊢[PRAAx] same (pull (rightMap B G N N N) U N)
      (rightMap (adjoint U N N) (rightMap B (rightMap G U N N N) N N N) N N N) N N :=
    pre (adjoint U N N) N (assoc B G U N N N N)
  have p2 : Γ ⊢[PRAAx] same (rightMap (adjoint U N N) (rightMap B (rightMap G U N N N) N N N) N N N)
      (rightMap (rightMap (adjoint U N N) B N N N) (rightMap G U N N N) N N N) N N :=
    flip (assoc (adjoint U N N) B (rightMap G U N N N) N N N N)
  have p3 := post (Γ := Γ) (rightMap G U N N N) N (adjoint_codedRealify_mul_blockId (F0 := F0) (F1 := F1) (W := W))
  have p4 := assoc (Γ := Γ) B V (rightMap G U N N N) N N N N
  have p5 : Γ ⊢[PRAAx] same (rightMap V (rightMap G U N N N) N N N)
      (codedRealify (okPull0 H0 H1 F0 F1 W) (okPull1 H0 H1 F0 F1 W) W) N N :=
    chain (pre V N (codedRealify_mul H0 H1 F0 F1 W))
      (codedRealify_mul (okAdj0 F0 F1 W) (okAdj1 F0 F1 W)
        (okMul0 H0 H1 F0 F1 W) (okMul1 H0 H1 F0 F1 W) W)
  exact chain p1 (chain p2 (chain p3 (chain p4 (pre B N p5))))

theorem codedTraceForm_inj {H0 H1 K0 K1 W : PTm n}
    (hH0 : Γ ⊢[PRAAx] canonicalCells H0 W W) (hH1 : Γ ⊢[PRAAx] canonicalCells H1 W W)
    (hK0 : Γ ⊢[PRAAx] canonicalCells K0 W W) (hK1 : Γ ⊢[PRAAx] canonicalCells K1 W W)
    (h : Γ ⊢[PRAAx] same (codedTraceForm H0 H1 W) (codedTraceForm K0 K1 W) (two * W) (two * W)) :
    Γ ⊢[PRAAx] same H0 K0 W W ⋏ same H1 K1 W W := by
  let N := two * W
  let A := adjBlockIdMat W
  let c := naturalPoint (num 9239 : PTm n)
  let invC := ofGaussian oneCode (num 9239 : PTm n)
  have cancelLeft : ∀ {X : PTm n},
      (Γ ⊢[PRAAx] canonicalCells X N N) →
      (Γ ⊢[PRAAx] same (rightMap A (rightMap (blockIdMat W) X N N N) N N N) (matScale c X N N) N N) := by
    intro X hX
    exact chain (flip (assoc A (blockIdMat W) X N N N N))
      (chain (post X N (blockIdMat_mul_adj W))
        (chain (rightMap_scale_left c (matId N) X N N N)
          (matScale_congr (.eqRefl c) (rightMap_id_left X N N hX))))
  have hScaled := chain (flip (cancelLeft (codedRealify_canonical H0 H1 W)))
    (chain (pre A N h) (cancelLeft (codedRealify_canonical K0 K1 W)))
  have h9239 : Γ ⊢[PRAAx] le one (num 9239 : PTm n) := by ipra_le!
  have hMul : Γ ⊢[PRAAx] qmul invC c ≐ qone :=
    (qmul_commutative invC c).eqTrans (qmul_naturalPoint_ofGaussian_oneCode h9239)
  have unscale : ∀ {X : PTm n},
      (Γ ⊢[PRAAx] canonicalCells X N N) →
      (Γ ⊢[PRAAx] same (matScale invC (matScale c X N N) N N) X N N) := by
    intro X hX
    exact chain (matScale_mul invC c X N N)
      (chain (matScale_congr hMul (same_refl X N N)) (matScale_one X N N hX))
  have hReal := chain (flip (unscale (codedRealify_canonical H0 H1 W)))
    (chain (matScale_congr (.eqRefl invC) hScaled) (unscale (codedRealify_canonical K0 K1 W)))
  exact codedRealify_inj hH0 hH1 hK0 hK1 hReal

theorem coded_trace_family_of_hermitian_isometry {H0 H1 H0' H1' F0 F1 W : PTm n}
    (hF0 : Γ ⊢[PRAAx] canonicalCells F0 W W) (hF1 : Γ ⊢[PRAAx] canonicalCells F1 W W)
    (h0 : Γ ⊢[PRAAx] same (okPull0 H0' H1' F0 F1 W) H0 W W)
    (h1 : Γ ⊢[PRAAx] same (okPull1 H0' H1' F0 F1 W) H1 W W) :
    let U := codedRealify F0 F1 W
    let G := codedTraceForm H0 H1 W
    let G' := codedTraceForm H0' H1' W
    let N := two * W
    Γ ⊢[PRAAx]
      same (pull G' U N) G N N ⋏
      same (pull (rightMap G' (omegaMat W) N N N) U N) (rightMap G (omegaMat W) N N N) N N := by
  intro U G G' N
  have hIso : Γ ⊢[PRAAx] same (pull G' U N) G N N :=
    chain (codedTraceForm_pull H0' H1' F0 F1 W) (pre (blockIdMat W) N (codedRealify_congr h0 h1))
  have hComm := codedRealify_commute_omegaMat hF0 hF1
  have hIsoΩ : Γ ⊢[PRAAx] same (pull (rightMap G' (omegaMat W) N N N) U N)
      (rightMap G (omegaMat W) N N N) N N :=
    chain (pre (adjoint U N N) N (assoc G' (omegaMat W) U N N N N))
      (chain (pre (adjoint U N N) N (pre G' N (flip hComm)))
        (chain (pre (adjoint U N N) N (flip (assoc G' U (omegaMat W) N N N N)))
          (chain (flip (assoc (adjoint U N N) (rightMap G' U N N N) (omegaMat W) N N N N))
            (post (omegaMat W) N hIso))))
  exact .andI hIso hIsoΩ

theorem coded_cm_hermitian_of_trace_family {H0 H1 H0' H1' A U d W : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hH0 : Γ ⊢[PRAAx] canonicalCells H0 W W) (hH1 : Γ ⊢[PRAAx] canonicalCells H1 W W)
    (hU : Γ ⊢[PRAAx] canonicalCells U (two * W) (two * W))
    (hAG : Γ ⊢[PRAAx] same (rightMap A (codedTraceForm H0 H1 W) (two * W) (two * W) (two * W))
      (matScale (naturalPoint d) (matId (two * W)) (two * W) (two * W)) (two * W) (two * W))
    (hIso : Γ ⊢[PRAAx] same (pull (codedTraceForm H0' H1' W) U (two * W))
      (codedTraceForm H0 H1 W) (two * W) (two * W))
    (hIsoΩ : Γ ⊢[PRAAx] same
      (pull (rightMap (codedTraceForm H0' H1' W) (omegaMat W) (two * W) (two * W) (two * W)) U (two * W))
      (rightMap (codedTraceForm H0 H1 W) (omegaMat W) (two * W) (two * W) (two * W)) (two * W) (two * W)) :
    let F0 := unrealify0 U W
    let F1 := unrealify1 U W
    Γ ⊢[PRAAx]
      same U (codedRealify F0 F1 W) (two * W) (two * W) ⋏
      same (okPull0 H0' H1' F0 F1 W) H0 W W ⋏
      same (okPull1 H0' H1' F0 F1 W) H1 W W := by
  intro F0 F1
  have hComm := coded_commute_of_two_forms_general hd hU (omegaMat_canonical W) hAG hIso hIsoΩ
  have hReal := codedRealify_of_commute_omegaMat hU hComm
  have hIsoReal := chain (pull_congr (same_refl (codedTraceForm H0' H1' W) (two * W) (two * W)) (flip hReal)) hIso
  have hTraceEq := chain
    (flip (codedTraceForm_pull H0' H1' F0 F1 W))
    hIsoReal
  have hParts := codedTraceForm_inj (okPull0_canonical H0' H1' F0 F1 W) (okPull1_canonical H0' H1' F0 F1 W)
    hH0 hH1 hTraceEq
  exact .andI hReal hParts

theorem tower_lattice_eq_codedTraceForm (s e : PTm n) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let W := phi q
    let C := ordinaryCycForm towerAlpha towerBeta (pairT s e)
    Γ ⊢[PRAAx] same (towerLattice s e) (codedTraceForm C (matZero W W) W) (two * W) (two * W) := by
  intro q W C
  have hCint := (iter_spec bases (exponents towerAlpha towerBeta) (num 5) (pairT s e)
    (bases_guard (Γ := Γ) (num 5) (pairT s e))).andE₂.andE₂.andE₁
  have hW := tower_width_eq (Γ := Γ) s e
  have hCcan := canonicalCells_congr_dim hW hW (canonicalCells_of_integerCells hCint)
  exact chain (tower_lattice_kron_eq (Γ := Γ) s e) (flip (codedTraceForm_zero_part C W hCcan))

theorem tower_cm_hermitian_of_trace_family (s e H0' H1' U : PTm n)
    (hU : Γ ⊢[PRAAx] canonicalCells U
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIso : Γ ⊢[PRAAx] same
      (pull (codedTraceForm H0' H1' (phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) U
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
      (towerLattice s e)
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIsoΩ : Γ ⊢[PRAAx] same
      (pull (rightMap (codedTraceForm H0' H1' (phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (omegaMat (phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
      (rightMap (towerLattice s e)
        (omegaMat (phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let W := phi q
    let N := two * W
    let C := ordinaryCycForm towerAlpha towerBeta (pairT s e)
    let F0 := unrealify0 U W
    let F1 := unrealify1 U W
    Γ ⊢[PRAAx]
      same U (codedRealify F0 F1 W) N N ⋏
      same (okPull0 H0' H1' F0 F1 W) C W W ⋏
      same (okPull1 H0' H1' F0 F1 W) (matZero W W) W W := by
  intro q W N C F0 F1
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  have hKEq := tower_lattice_eq_codedTraceForm (Γ := Γ) s e
  have hCint := (iter_spec bases (exponents towerAlpha towerBeta) (num 5) (pairT s e)
    (bases_guard (Γ := Γ) (num 5) (pairT s e))).andE₂.andE₂.andE₁
  have hW := tower_width_eq (Γ := Γ) s e
  have hCcan := canonicalCells_congr_dim hW hW (canonicalCells_of_integerCells hCint)
  have hAG := chain (pre (towerLatticeInv s e) N (flip hKEq)) hEx.andE₂.andE₂.andE₂.andE₂.andE₂
  have hIso' := chain hIso hKEq
  have hIsoΩ' := chain hIsoΩ (post (omegaMat W) N hKEq)
  exact coded_cm_hermitian_of_trace_family hEx.andE₁ hCcan (matZero_canonical W W) hU
    hAG hIso' hIsoΩ'

private theorem abs_fst_num_congr {a b B : PTm n}
    (h : Γ ⊢[PRAAx] a ≐ b)
    (hb : Γ ⊢[PRAAx] le (zabs (numeratorOf (fstT a))) B) :
    Γ ⊢[PRAAx] le (zabs (numeratorOf (fstT b))) B := by
  have hEq : Γ ⊢[PRAAx] zabs (numeratorOf (fstT a)) ≐ zabs (numeratorOf (fstT b)) := by
    ipra_congr (zabs (numeratorOf (fstT (var 0))) : PTm 1) with [h]
      using [subst_zabs, numeratorOf, ZT.subst, subst_fstT]
  exact le_congr hEq (.eqRefl B) hb

theorem tower_cm_automorphism_const_bound (s e U i j : PTm n)
    (hUcan : Γ ⊢[PRAAx] canonicalCells U
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIntU : Γ ⊢[PRAAx] integerCells U
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hAuto : Γ ⊢[PRAAx] same
      (pull (towerLattice s e) U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
      (towerLattice s e)
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hAutoΩ : Γ ⊢[PRAAx] same
      (pull (rightMap (towerLattice s e)
        (omegaMat (phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
      (rightMap (towerLattice s e)
        (omegaMat (phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hi : Γ ⊢[PRAAx] lt i (phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j (phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let W := phi q
    let N := two * W
    let C := ordinaryCycForm towerAlpha towerBeta (pairT s e)
    let F0 := unrealify0 U W
    let F1 := unrealify1 U W
    Γ ⊢[PRAAx]
      same U (codedRealify F0 F1 W) N N ⋏
      same (okPull0 C (matZero W W) F0 F1 W) C W W ⋏
      same (okPull1 C (matZero W W) F0 F1 W) (matZero W W) W W ⋏
      integerCells F0 W ⋏
      integerCells F1 W ⋏
      le (zabs (numeratorOf (fstT (cell F0 i j)))) (num 123) ⋏
      le (zabs (numeratorOf (fstT (cell F1 i j)))) (num 123) := by
  intro q W N C F0 F1
  have hKEq := tower_lattice_eq_codedTraceForm (Γ := Γ) s e
  have hIso := chain (pull_congr (flip hKEq) (same_refl U N N)) hAuto
  have hIsoΩ := chain (pull_congr (post (omegaMat W) N (flip hKEq)) (same_refl U N N)) hAutoΩ
  have hCM := tower_cm_hermitian_of_trace_family s e C (matZero W W) U hUcan hIso hIsoΩ
  have hB0 := tower_lattice_automorphism_const_bound s e U i j hUcan hIntU hAuto
    (lt_two_mul_left hi) (lt_two_mul_left hj)
  have hB1 := tower_lattice_automorphism_const_bound s e U (W + i) j hUcan hIntU hAuto
    (lt_two_mul_right hi) (lt_two_mul_left hj)
  exact .andI hCM.andE₁ (.andI hCM.andE₂.andE₁ (.andI hCM.andE₂.andE₂
    (.andI (unrealify0_integer hIntU) (.andI (unrealify1_integer hIntU)
      (.andI (abs_fst_num_congr (unrealify0_at U W i j hi hj).eqSymm hB0)
        (abs_fst_num_congr (unrealify1_at U W i j hi hj).eqSymm hB1))))))

end TraceFamilyClassification

#print axioms left_inverse_is_right_inverse
#print axioms coded_isometry_two_sided_inverse
#print axioms coded_isometry_reverse
#print axioms coded_commute_of_two_forms_general
#print axioms omegaMat_quadratic
#print axioms kron_block_pull_omega
#print axioms codedRealify_mul
#print axioms codedRealify_of_commute_omegaMat
#print axioms codedTraceForm_pull
#print axioms coded_trace_family_of_hermitian_isometry
#print axioms coded_cm_hermitian_of_trace_family
#print axioms tower_cm_hermitian_of_trace_family
#print axioms tower_cm_automorphism_const_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedTraceFamily

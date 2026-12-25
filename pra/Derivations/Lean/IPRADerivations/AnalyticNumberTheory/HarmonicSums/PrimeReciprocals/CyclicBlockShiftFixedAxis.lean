import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFieldCycle
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockShift
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockShiftCommutation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicFirstBlock
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.QuadraticBlockFixedAxis

/-! # General-degree block-power cyclic action and fixed-axis inclusion

Assembles the block-diagonal cyclic generator
`S = diag(I_h, U, U², ..., U^{N-1})` on any commutative order `p` whose
multiplication table acts as a degree-`N` block shift over a commutative base
order `q` (`p.d ≐ N * q.d`), given a regular wrap carry `B` and an
`integralCycle q.E q.e U q.d N`:

1. `blockPowerSummand`, `blockPowerAction`, `rowBlock`, `isBlockShiftTable`,
   `isBlockShiftTable_at`, `shifts_congr_factor`, and
   `isBlockShiftTable_of_quadratic`.
2. `blockPowerAction_integer`, `blockPowerAction_block`,
   `blockPowerAction_firstBlock`, `inclusion_stdCol_zero`,
   `blockPowerAction_fixes_unit`.
3. `blockPowerAction_power_block` and `blockPowerAction_period` (`S^N ≈ I_d`).
4. `rowBlock_blockPowerAction` and `blockPowerAction_axis` (using `freePowers`
   to annihilate every non-zero block `1 ≤ u < N`).
5. `blockShift_regRep_block`, `blockShift_firstBlock_regular`, and
   `blockShift_respects_blockPowerAction` (`respects p.E S p.d`).
6. Public `OrderProgram` packaging:
   - `blockShift_cyclicFixedAxis`, `blockShift_cyclicInclusion`,
     `blockShift_relativeNorm`
   - `blockShift_maximalCyclicQuotient_card_{le,eq,eq_of_base_rows}`
   - `blockShift_residueOrbit_{selectedProjection,card_le}`

Generalizes `QuadraticBlockFixedAxis.lean` from `N = two` to arbitrary `N ≥ 1`.
Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence (transpose_lookup)
open LeanProofs.IPRA.Analysis.RationalArgmin (subst_rationalEq)
open LeanProofs.IPRA.Analysis.RationalBlockCarry (factor subst_factor factor_zero)
open LeanProofs.IPRA.Analysis.RationalBlockRank (regular_comm)
open LeanProofs.IPRA.Analysis.RationalBlockShift (shifts subst_shifts step_at)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matAdd_congr_matEq matAdd_zero_left matAdd_zero_right
   matMul_zero_left matMul_zero_right zeroMat subst_zeroMat zeroMat_at)
open LeanProofs.IPRA.Analysis.RationalCoupled (algMul_comm)
open LeanProofs.IPRA.Analysis.RationalCyclicAction
  (power subst_power power_zero power_succ power_add power_mul
   freePowers freePowers_at integralCycle)
open LeanProofs.IPRA.Analysis.RationalCyclicProduct (respects subst_respects)
open LeanProofs.IPRA.Analysis.RationalDivision (rationalEq_refl rationalEq_of_eq rationalEq_trans)
open LeanProofs.IPRA.Analysis.RationalFirstBlock
  (block subst_block block_standard inclusion subst_inclusion projection standard_pair)
open LeanProofs.IPRA.Analysis.RationalGreedySubspaceSelection
  (matSum subst_matSum matSum_zero matSum_succ)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerRect subst_integerRect integer_identity integer_mul integer_kron
   integer_power integer_matSum)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalKroneckerProduct
  (matKron subst_matKron matMul_matKron matKron_congr_matEq matKron_id
   matKron_sub_left kron_quo_lt)
open LeanProofs.IPRA.Analysis.RationalLatticeBox (stdRow subst_stdRow integer_stdRow integer_column)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat subst_identityMat matEq subst_matEq matEq_at matEq_refl matEq_symm matEq_trans
   matMul subst_matMul matMul_assoc matMul_congr_left matMul_congr_right
   matMul_id_left matMul_id_right)
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity (matMul_add_left matMul_add_right)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling (scaleMat)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (matSub matSub_self matSub_congr_matEq matMul_sub_left)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (regular_power)
open LeanProofs.IPRA.Analysis.RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (isRatAlg isCommRatAlg subst_isCommRatAlg inRegAlg subst_inRegAlg inRegAlg_regRep
   regRep subst_regRep regRep_congr_matEq regRep_stdCol regRep_algMul
   stdCol subst_stdCol stdCol_off colOfMat_at matMul_stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

/-- Summand `(u, (N, (h, U))) ↦ (e_u e_u^T) ⊗ U^u` of dimension `(N * h) × (N * h)`. -/
def blockPowerSummand : PTm 2 :=
  let u := var 0
  let N := fstT (var 1)
  let h := fstT (sndT (var 1))
  let U := sndT (sndT (var 1))
  matKron (matMul (stdCol N u) (stdRow N u) N one N) (power U h u) N N h h

/-- The block-diagonal cyclic action `diag(I_h, U, U², ..., U^{N-1})` on dimension `N * h`. -/
def blockPowerAction {n : ℕ} (U N h : PTm n) : PTm n :=
  matSum blockPowerSummand N (pairT N (pairT h U)) (N * h)

ipra_subst blockPowerAction [subst_matSum]

/-- Row projection onto summand `u` among `N` blocks of width `h`. -/
def rowBlock {n : ℕ} (N h u : PTm n) : PTm n :=
  matKron (stdRow N u) (identityMat h) one N h h

ipra_subst rowBlock [subst_matKron, subst_stdRow, subst_identityMat]

/-- Predicate asserting that every basis matrix `entry Ep j` (`j < d`) shifts the `N`
blocks of width `h` by `entry Eq (rem j h)` with wrap carry `B`. -/
def isBlockShiftTable {n : ℕ} (Ep Eq B N h d : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    shifts (entry (Syn.shift Ep) (var 0))
      (entry (Syn.shift Eq) (rem (var 0) (Syn.shift h)))
      (Syn.shift B) (Syn.shift N) (Syn.shift h) (Syn.shift d) (quo (var 0) (Syn.shift h)))

ipra_subst isBlockShiftTable [subst_shifts, subst_entry, quo, rem]

theorem isBlockShiftTable_at {n : ℕ} {Γ : List (Fm PTm n)} {Ep Eq B N h d j : PTm n}
    (htab : Γ ⊢[PRAAx] isBlockShiftTable Ep Eq B N h d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] shifts (entry Ep j) (entry Eq (rem j h)) B N h d (quo j h) := by
  ipra_elim htab at j with [hj] using [isBlockShiftTable, subst_shifts, subst_entry, quo, rem]

theorem shifts_congr_factor {n : ℕ} {Γ : List (Fm PTm n)} {E X X' B N h d s : PTm n}
    (hXX' : Γ ⊢[PRAAx] matEq X X' h h) (hsh : Γ ⊢[PRAAx] shifts E X B N h d s) :
    Γ ⊢[PRAAx] shifts E X' B N h d s := by
  unfold shifts
  ipra_enter [hu] with [hXX', hsh] using [RationalBlockShift.subst_step, subst_shifts]
  have hstep := step_at hsh hu
  unfold RationalBlockShift.step at hstep ⊢
  refine matEq_trans hstep (matMul_congr_right _ _ _ _ ?_)
  exact matMul_congr_right _ _ _ _ hXX'

theorem isBlockShiftTable_of_quadratic {n : ℕ} {Γ : List (Fm PTm n)} {Ep Eq B h d : PTm n}
    (htab : Γ ⊢[PRAAx] isQuadraticBlockTable Ep Eq B h d) :
    Γ ⊢[PRAAx] isBlockShiftTable Ep Eq B two h d := by
  unfold isBlockShiftTable
  ipra_enter [hj] with [htab] using [subst_shifts, subst_entry, quo, rem]
  exact isQuadraticBlockTable_at htab hj

section AlgebraicIdentities

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem inst2_blockPowerSummand (U N h u : PTm n) :
    Γ ⊢[PRAAx] inst2 blockPowerSummand u (pairT N (pairT h U)) ≐
      matKron (matMul (stdCol N u) (stdRow N u) N one N) (power U h u) N N h h := by
  change Γ ⊢[PRAAx] Syn.subst ![u, pairT N (pairT h U)] blockPowerSummand ≐ _
  simp only [blockPowerSummand, subst_matKron, subst_matMul, subst_stdCol, subst_stdRow,
    subst_power, subst_fstT, subst_sndT, PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_pair_simp using [subst_matKron, subst_matMul, subst_stdCol, subst_stdRow, subst_power]

attribute [irreducible] blockPowerSummand

private theorem inst2_congr_first (f : PTm 2) {a b : PTm n} (y : PTm n)
    (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] inst2 f a y ≐ inst2 f b y :=
  RewriteTactics.eqCongrPairs_of_eq f ![⟨a, b, hab⟩, ⟨y, y, .eqRefl y⟩]
    (by simp only [inst2]; congr 1; funext i; fin_cases i <;> rfl)
    (by simp only [inst2]; congr 1; funext i; fin_cases i <;> rfl)

private theorem block_congr_idx (N h : PTm n) {a b : PTm n} (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] block N h a ≐ block N h b :=
  RewriteTactics.eqCongrPairs_of_eq (block (var 1) (var 2) (var 0))
    ![⟨a, b, hab⟩, ⟨N, N, .eqRefl N⟩, ⟨h, h, .eqRefl h⟩]
    (by simp only [subst_block, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])
    (by simp only [subst_block, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])

private theorem rowBlock_congr_idx (N h : PTm n) {a b : PTm n} (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] rowBlock N h a ≐ rowBlock N h b :=
  RewriteTactics.eqCongrPairs_of_eq (rowBlock (var 1) (var 2) (var 0))
    ![⟨a, b, hab⟩, ⟨N, N, .eqRefl N⟩, ⟨h, h, .eqRefl h⟩]
    (by simp only [subst_rowBlock, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])
    (by simp only [subst_rowBlock, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])

private theorem power_congr_exp (U h : PTm n) {a b : PTm n} (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] power U h a ≐ power U h b :=
  RewriteTactics.eqCongrPairs_of_eq (power (var 1) (var 2) (var 0))
    ![⟨a, b, hab⟩, ⟨U, U, .eqRefl U⟩, ⟨h, h, .eqRefl h⟩]
    (by simp only [subst_power, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])
    (by simp only [subst_power, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])

private theorem stdRow_mul_stdCol_ne {N u v : PTm n}
    (hu : Γ ⊢[PRAAx] lt u N) (hv : Γ ⊢[PRAAx] lt v N) (hne : Γ ⊢[PRAAx] neg (u ≐ v)) :
    Γ ⊢[PRAAx] matEq (matMul (stdRow N u) (stdCol N v) one N one) (zeroMat one one) one one := by
  have hz : Γ ⊢[PRAAx] lt (zero : PTm n) one := le_refl one
  have hcol := matMul_stdCol (stdRow N u) one N v hv
  exact RationalSingleBlock.one_by_one (rationalEq_trans (matEq_at hcol hz hz) (rationalEq_of_eq (
    (colOfMat_at (stdRow N u) v one zero hz).eqTrans
      ((transpose_lookup (stdCol N u) N one zero v hz hv).eqTrans
        ((stdCol_off N u v hv hu (Order.ne_symm hne)).eqTrans
          (zeroMat_at one one zero zero hz hz).eqSymm)))))

private theorem matKron_zero_left_local (B m s u v : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron (zeroMat m s) B m s u v) (zeroMat (m * u) (s * v)) (m * u) (s * v) :=
  matEq_trans (matKron_congr_matEq (matEq_symm (matSub_self (zeroMat m s) m s)) (matEq_refl B u v))
    (matEq_trans (matKron_sub_left _ _ _ _ _ _ _) (matSub_self _ _ _))

private def blockEq {k : ℕ} (A B N h d r : PTm k) : Fm PTm k :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (matMul (Syn.shift A) (block (Syn.shift N) (Syn.shift h) (var 0))
        (Syn.shift r) (Syn.shift d) (Syn.shift h))
      (matMul (Syn.shift B) (block (Syn.shift N) (Syn.shift h) (var 0))
        (Syn.shift r) (Syn.shift d) (Syn.shift h))
      (Syn.shift r) (Syn.shift h))

ipra_subst blockEq [subst_matEq, subst_matMul, subst_block, Syn.subst_shift, Syn.shift_subst]

private theorem blockEq_at {A B N h d r u : PTm n}
    (hblk : Γ ⊢[PRAAx] blockEq A B N h d r) (hu : Γ ⊢[PRAAx] lt u N) :
    Γ ⊢[PRAAx] matEq (matMul A (block N h u) r d h) (matMul B (block N h u) r d h) r h := by
  ipra_elim hblk at u with [hu] using [blockEq, subst_matEq, subst_matMul, subst_block]

private theorem matEq_of_blocks {A B N h d r : PTm n}
    (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (hblk : Γ ⊢[PRAAx] blockEq A B N h d r) :
    Γ ⊢[PRAAx] matEq A B r d := by
  apply RationalMatrixAlgebra.matEq_of_action
  unfold RationalMatrixAlgebra.sameAction
  ipra_enter [hi] with [hh, dim, hblk] using [subst_matEq, subst_matMul, subst_stdCol, subst_blockEq]
  ipra_scope i sh Δ
  have hu : Δ ⊢[PRAAx] lt (quo i (sh h)) (sh N) :=
    kron_quo_lt (lt_congr (.eqRefl _) dim hi)
  have hcol := RationalBlockShift.standard (Γ := Δ) (N := sh N) (h := sh h)
    (d := sh d) (i := i) dim hh hi
  have hstep := blockEq_at hblk hu
  let Bu := block (sh N) (sh h) (quo i (sh h))
  let ec := stdCol (sh h) (rem i (sh h))
  exact ipra_chain matEq_trans [
    matMul_congr_right (sh A) (sh r) (sh d) one (matEq_symm hcol),
    matEq_symm (matMul_assoc (sh A) Bu ec (sh r) (sh d) (sh h) one),
    matMul_congr_left ec (sh r) (sh h) one hstep,
    matMul_assoc (sh B) Bu ec (sh r) (sh d) (sh h) one,
    matMul_congr_right (sh B) (sh r) (sh d) one hcol]

private theorem power_eq_id {V h : PTm n} (k : PTm n)
    (hV : Γ ⊢[PRAAx] matEq V (identityMat h) h h) :
    Γ ⊢[PRAAx] matEq (power V h k) (identityMat h) h h := by
  ipra_binduct k using [subst_matEq, subst_power, subst_identityMat]
  · exact RationalMatrixAlgebra.matEq_of_eq (power_zero V h)
  · ipra_step [ih] with [hV] using [subst_matEq, subst_power, subst_identityMat]
    ipra_scope j sh Δ
    exact ipra_chain matEq_trans [
      RationalMatrixAlgebra.matEq_of_eq (power_succ (sh V) (sh h) j),
      matMul_congr_left (power (sh V) (sh h) j) (sh h) (sh h) (sh h) hV,
      matMul_id_left (power (sh V) (sh h) j) (sh h) (sh h),
      ih]

private theorem summand_block_eq {U N h u : PTm n} (hu : Γ ⊢[PRAAx] lt u N) :
    Γ ⊢[PRAAx] matEq
      (matMul (inst2 blockPowerSummand u (pairT N (pairT h U))) (block N h u) (N * h) (N * h) h)
      (matMul (block N h u) (power U h u) (N * h) h h) (N * h) h := by
  refine matEq_trans
    (matMul_congr_left (block N h u) (N * h) (N * h) h
      (RationalMatrixAlgebra.matEq_of_eq (inst2_blockPowerSummand U N h u))) ?_
  have hP : Γ ⊢[PRAAx] matEq
      (matMul (matMul (stdCol N u) (stdRow N u) N one N) (stdCol N u) N N one)
      (stdCol N u) N one :=
    ipra_chain matEq_trans [
      matMul_assoc (stdCol N u) (stdRow N u) (stdCol N u) N one N one,
      matMul_congr_right (stdCol N u) N one one (standard_pair hu),
      matMul_id_right (stdCol N u) N one]
  have h1 := ipra_chain matEq_trans [
    matMul_matKron (Γ := Γ) (matMul (stdCol N u) (stdRow N u) N one N) (power U h u)
      (stdCol N u) (identityMat h) N N one h h h,
    matKron_congr_matEq hP (matMul_id_right (power U h u) h h)]
  have h2 := ipra_chain matEq_trans [
    matMul_matKron (Γ := Γ) (stdCol N u) (identityMat h) (identityMat one) (power U h u)
      N one one h h h,
    matKron_congr_matEq (matMul_id_right (stdCol N u) N one)
      (matMul_id_left (power U h u) h h)]
  have h12 := matEq_trans h1 (matEq_symm h2)
  ipra_rw [one_mul h] at h12 using [subst_matEq, subst_matMul, subst_block, subst_matKron, subst_stdCol, subst_stdRow, subst_power, subst_identityMat]
  exact matEq_trans h12
    (matMul_congr_right (block N h u) (N * h) h h
      (RationalMetricGraph.kron_one_left (power U h u) h h))

private theorem summand_block_ne {U N h j u : PTm n}
    (hj : Γ ⊢[PRAAx] lt j N) (hu : Γ ⊢[PRAAx] lt u N) (hne : Γ ⊢[PRAAx] neg (j ≐ u)) :
    Γ ⊢[PRAAx] matEq
      (matMul (inst2 blockPowerSummand j (pairT N (pairT h U))) (block N h u) (N * h) (N * h) h)
      (zeroMat (N * h) h) (N * h) h := by
  refine matEq_trans
    (matMul_congr_left (block N h u) (N * h) (N * h) h
      (RationalMatrixAlgebra.matEq_of_eq (inst2_blockPowerSummand U N h j))) ?_
  have hP : Γ ⊢[PRAAx] matEq
      (matMul (matMul (stdCol N j) (stdRow N j) N one N) (stdCol N u) N N one)
      (zeroMat N one) N one :=
    ipra_chain matEq_trans [
      matMul_assoc (stdCol N j) (stdRow N j) (stdCol N u) N one N one,
      matMul_congr_right (stdCol N j) N one one (stdRow_mul_stdCol_ne hj hu hne),
      matMul_zero_right N one one (stdCol N j)]
  have h1 := ipra_chain matEq_trans [
    matMul_matKron (matMul (stdCol N j) (stdRow N j) N one N) (power U h j)
      (stdCol N u) (identityMat h) N N one h h h,
    matKron_congr_matEq hP (matMul_id_right (power U h j) h h),
    matKron_zero_left_local (power U h j) N one h h]
  ipra_rw [one_mul h] at h1 using [subst_matEq, subst_matMul, subst_block, subst_zeroMat, subst_matKron, subst_stdCol, subst_stdRow, subst_power, subst_identityMat]
  exact h1

private theorem summand_id_factor (N h u : PTm n) :
    Γ ⊢[PRAAx] matEq
      (inst2 blockPowerSummand u (pairT N (pairT h (identityMat h))))
      (matMul (block N h u) (rowBlock N h u) (N * h) h (N * h)) (N * h) (N * h) := by
  refine matEq_trans
    (RationalMatrixAlgebra.matEq_of_eq (inst2_blockPowerSummand (identityMat h) N h u)) ?_
  have hmul := matMul_matKron (Γ := Γ) (stdCol N u) (identityMat h) (stdRow N u) (identityMat h)
    N one N h h h
  ipra_rw [one_mul h] at hmul using [subst_matEq, subst_matMul, subst_block, subst_rowBlock, subst_matKron, subst_stdCol, subst_stdRow, subst_identityMat]
  exact matEq_trans
    (matKron_congr_matEq (matEq_refl _ N N)
      (matEq_trans (power_eq_id u (matEq_refl _ h h))
        (matEq_symm (matMul_id_left (identityMat h) h h))))
    (matEq_symm hmul)

/-- `blockPowerAction U N h` is integral whenever `U` is integral. -/
theorem blockPowerAction_integer {U N h d : PTm n}
    (hU : Γ ⊢[PRAAx] integerRect U h h) (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] integerRect (blockPowerAction U N h) d d := by
  ipra_rw [dim] using [subst_integerRect, subst_blockPowerAction]
  unfold blockPowerAction
  apply integer_matSum
  ipra_enter [hu] with [hU] using [subst_integerRect, subst_inst2, subst_pairT]
  ipra_rw [inst2_blockPowerSummand (Syn.shift U) (Syn.shift N) (Syn.shift h) (var 0)]
    using [subst_integerRect, subst_inst2, subst_pairT, subst_matKron, subst_matMul, subst_stdCol, subst_stdRow, subst_power]
  have hp := integer_mul
    (integer_column (j := var 0) (integer_identity (Syn.shift N)) hu)
    (integer_stdRow (i := var 0) hu)
  exact integer_kron hp (integer_power (var 0) hU)

private theorem matSum_mul_succ (F : PTm 2) (j y m B c : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matSum F (succ j) y m) B m m c)
      (matAdd (matMul (matSum F j y m) B m m c) (matMul (inst2 F j y) B m m c) m c) m c :=
  matEq_trans (matMul_congr_left B m m c (matSum_succ F j y m))
    (matMul_add_left (matSum F j y m) (inst2 F j y) B m m c)

private theorem blockPowerAction_partial {U N h u : PTm n} (k : PTm n)
    (hu : Γ ⊢[PRAAx] lt u N) :
    let p := pairT N (pairT h U)
    let m := N * h
    Γ ⊢[PRAAx] le k N ⟶
      ((le k u ⟶ matEq (matMul (matSum blockPowerSummand k p m) (block N h u) m m h)
          (zeroMat m h) m h) ⋏
       (lt u k ⟶ matEq (matMul (matSum blockPowerSummand k p m) (block N h u) m m h)
          (matMul (block N h u) (power U h u) m h h) m h)) := by
  dsimp only
  ipra_binduct k using [subst_matEq, subst_matMul, subst_matSum, subst_block,
    subst_zeroMat, subst_power, subst_pairT]
  · ipra_enter [_h0]
    refine .andI (.impI ?_) (.impI (lt_zero_absurd _ Prf.hyp0))
    exact matEq_trans
      (matMul_congr_left (block N h u) (N * h) (N * h) h (matSum_zero blockPowerSummand (pairT N (pairT h U)) (N * h)))
      (matMul_zero_left (N * h) (N * h) h (block N h u))
  · ipra_step [ih] with [hu] using [subst_matEq, subst_matMul, subst_matSum, subst_block,
      subst_zeroMat, subst_power, subst_pairT]
    ipra_enter [hsk] with [ih, hu] using [subst_matEq, subst_matMul, subst_matSum, subst_block,
      subst_zeroMat, subst_power, subst_pairT]
    ipra_scope j sh Δ
    let m' := sh N * sh h
    let h' := sh h
    let Bu := block (sh N) h' (sh u)
    have hk : Δ ⊢[PRAAx] lt j (sh N) := hsk
    have hih := ih.impE (le_of_lt hk)
    have hstep := matSum_mul_succ (Γ := Δ) blockPowerSummand j
      (pairT (sh N) (pairT h' (sh U))) m' Bu h'
    refine .andI ?_ ?_
    · ipra_enter [hsu]
      have hlt : _ ⊢[PRAAx] lt j (sh u) := lt_of_lt_of_le (le_refl (succ j)) hsu
      have hne : _ ⊢[PRAAx] neg (j ≐ sh u) := Common.ne_of_lt hlt
      exact ipra_chain matEq_trans [
        hstep.wk,
        matAdd_congr_matEq
          (hih.wk.andE₁.impE (le_of_lt hlt))
          (summand_block_ne hk.wk hu.wk hne),
        matAdd_zero_right _ m' h']
    · ipra_enter [hult]
      have hstep1 := hstep.wk (ψ := lt (sh u) (succ j))
      have hih1 := hih.wk (ψ := lt (sh u) (succ j))
      have hk1 := hk.wk (ψ := lt (sh u) (succ j))
      have hu1 := hu.wk (ψ := lt (sh u) (succ j))
      ipra_cases lt_succ_cases hult as [hlt, heq] with [hih1, hk1, hu1, hstep1]
      · have hne : _ ⊢[PRAAx] neg (j ≐ sh u) := Order.ne_symm (Common.ne_of_lt hlt)
        exact ipra_chain matEq_trans [
          hstep1,
          matAdd_congr_matEq (hih1.andE₂.impE hlt) (summand_block_ne hk1 hu1 hne),
          matAdd_zero_right _ m' h']
      · have hle : _ ⊢[PRAAx] le j (sh u) := le_congr (.eqRefl j) heq.eqSymm (le_refl j)
        have hinst := RationalMatrixAlgebra.matEq_of_eq (M := m') (N := m')
          (inst2_congr_first blockPowerSummand (pairT (sh N) (pairT h' (sh U))) heq.eqSymm)
        exact ipra_chain matEq_trans [
          hstep1,
          matAdd_congr_matEq (hih1.andE₁.impE hle)
            (matEq_trans (matMul_congr_left Bu m' m' h' hinst) (summand_block_eq hu1)),
          matAdd_zero_left _ m' h']

/-- Action of `blockPowerAction U N h` on the `u`-th block (`u < N`) is `U^u`. -/
theorem blockPowerAction_block {U N h d u : PTm n}
    (hu : Γ ⊢[PRAAx] lt u N) (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] matEq (matMul (blockPowerAction U N h) (block N h u) d d h)
      (matMul (block N h u) (power U h u) d h h) d h := by
  ipra_rw [dim] using [subst_matEq, subst_matMul, subst_block, subst_power, subst_blockPowerAction]
  unfold blockPowerAction
  exact ((blockPowerAction_partial (U := U) (N := N) (h := h) (u := u) N hu).impE (le_refl N)).andE₂.impE hu

/-- `blockPowerAction U N h` fixes the first block inclusion `inclusion N h`. -/
theorem blockPowerAction_firstBlock {U N h d : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] matEq (matMul (blockPowerAction U N h) (inclusion N h) d d h)
      (inclusion N h) d h := by
  have hb := blockPowerAction_block (U := U) (N := N) (h := h) (d := d) (u := zero) hN dim
  exact ipra_chain matEq_trans [
    hb,
    matMul_congr_right (inclusion N h) d h h (RationalMatrixAlgebra.matEq_of_eq (power_zero U h)),
    matMul_id_right (inclusion N h) d h]

/-- The first-block inclusion sends `stdCol h zero` to `stdCol d zero`. -/
theorem inclusion_stdCol_zero {N h d : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] matEq (matMul (inclusion N h) (stdCol h zero) d h one)
      (stdCol d zero) d one := by
  have h0 := block_standard (n := N) (h := h) (d := d) (s := zero) (k := zero) hN dim hh
  ipra_rw [zero_mul h, zero_add zero] at h0 using [subst_matEq, subst_matMul, subst_inclusion, subst_block, subst_stdCol]
  exact h0

/-- `blockPowerAction U N h` fixes the unit basis vector `stdCol d zero`. -/
theorem blockPowerAction_fixes_unit {U N h d : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] matEq (matMul (blockPowerAction U N h) (stdCol d zero) d d one)
      (stdCol d zero) d one := by
  have hunit := inclusion_stdCol_zero hN hh dim
  exact ipra_chain matEq_trans [
    matMul_congr_right (blockPowerAction U N h) d d one (matEq_symm hunit),
    matEq_symm (matMul_assoc (blockPowerAction U N h) (inclusion N h) (stdCol h zero)
      d d h one),
    matMul_congr_left (stdCol h zero) d h one (blockPowerAction_firstBlock hN dim),
    hunit]

/-- Action of `k`-th power `(blockPowerAction U N h)^k` on block `u` is `(U^u)^k`. -/
theorem blockPowerAction_power_block {U N h d u : PTm n} (k : PTm n)
    (hu : Γ ⊢[PRAAx] lt u N) (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] matEq (matMul (power (blockPowerAction U N h) d k) (block N h u) d d h)
      (matMul (block N h u) (power (power U h u) h k) d h h) d h := by
  ipra_binduct k using [subst_matEq, subst_matMul, subst_power, subst_block, subst_blockPowerAction]
  · exact ipra_chain matEq_trans [
      matMul_congr_left (block N h u) d d h (RationalMatrixAlgebra.matEq_of_eq (power_zero (blockPowerAction U N h) d)),
      matMul_id_left (block N h u) d h,
      matEq_symm (matMul_id_right (block N h u) d h),
      matMul_congr_right (block N h u) d h h (matEq_symm (RationalMatrixAlgebra.matEq_of_eq (power_zero (power U h u) h)))]
  · ipra_step [ih] with [hu, dim] using
      [subst_matEq, subst_matMul, subst_power, subst_block, subst_blockPowerAction]
    ipra_scope j sh Δ
    let S' := blockPowerAction (sh U) (sh N) (sh h)
    let Bu := block (sh N) (sh h) (sh u)
    let Uu := power (sh U) (sh h) (sh u)
    let d' := sh d
    let h' := sh h
    exact ipra_chain matEq_trans [
      matMul_congr_left Bu d' d' h' (RationalMatrixAlgebra.matEq_of_eq (power_succ S' d' j)),
      matMul_assoc S' (power S' d' j) Bu d' d' d' h',
      matMul_congr_right S' d' d' h' ih,
      matEq_symm (matMul_assoc S' Bu (power Uu h' j) d' d' h' h'),
      matMul_congr_left (power Uu h' j) d' h' h' (blockPowerAction_block hu dim),
      matMul_assoc Bu Uu (power Uu h' j) d' h' h' h',
      matMul_congr_right Bu d' h' h' (matEq_symm (RationalMatrixAlgebra.matEq_of_eq (power_succ Uu h' j)))]

/-- If `U^N ≈ I_h`, then `(blockPowerAction U N h)^N ≈ I_d`. -/
theorem blockPowerAction_period {U N h d : PTm n}
    (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (hper : Γ ⊢[PRAAx] matEq (power U h N) (identityMat h) h h) :
    Γ ⊢[PRAAx] matEq (power (blockPowerAction U N h) d N) (identityMat d) d d := by
  apply matEq_of_blocks hh dim
  unfold blockEq
  ipra_enter [hu] with [dim, hper] using
    [subst_matEq, subst_matMul, subst_power, subst_blockPowerAction, subst_identityMat, subst_block]
  ipra_scope u sh Δ
  let Bu := block (sh N) (sh h) u
  let d' := sh d
  let h' := sh h
  have hp := blockPowerAction_power_block (Γ := Δ) (U := sh U) (N := sh N) (h := h')
    (d := d') (u := u) (sh N) hu dim
  have hpow : Δ ⊢[PRAAx] matEq (power (power (sh U) h' u) h' (sh N))
      (identityMat h') h' h' :=
    ipra_chain matEq_trans [
      power_mul (Γ := Δ) (sh U) h' u (sh N),
      RationalMatrixAlgebra.matEq_of_eq (power_congr_exp (sh U) h' (mul_comm (sh N) u)),
      matEq_symm (power_mul (Γ := Δ) (sh U) h' (sh N) u),
      power_eq_id u hper]
  exact ipra_chain matEq_trans [
    hp,
    matMul_congr_right Bu d' h' h' hpow,
    matMul_id_right Bu d' h',
    matEq_symm (matMul_id_left Bu d' h')]

theorem rowBlock_block_eq {N h d u : PTm n}
    (hu : Γ ⊢[PRAAx] lt u N) (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] matEq (matMul (rowBlock N h u) (block N h u) h d h) (identityMat h) h h := by
  have eq := matEq_trans
    (matMul_matKron (stdRow N u) (identityMat h) (stdCol N u) (identityMat h) one N one h h h)
    (matKron_congr_matEq (standard_pair hu) (matMul_id_left (identityMat h) h h))
  ipra_rw [one_mul h] at eq using [subst_matEq, subst_matMul, subst_rowBlock, subst_block, subst_matKron, subst_identityMat]
  ipra_rw [dim] using [subst_matEq, subst_matMul, subst_rowBlock, subst_block, subst_identityMat]
  exact matEq_trans eq (RationalMetricGraph.kron_one_left (identityMat h) h h)

theorem rowBlock_block_ne {N h d u v : PTm n}
    (hu : Γ ⊢[PRAAx] lt u N) (hv : Γ ⊢[PRAAx] lt v N) (hne : Γ ⊢[PRAAx] neg (u ≐ v))
    (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] matEq (matMul (rowBlock N h u) (block N h v) h d h) (zeroMat h h) h h := by
  have eq := matEq_trans
    (matMul_matKron (stdRow N u) (identityMat h) (stdCol N v) (identityMat h) one N one h h h)
    (matKron_congr_matEq (stdRow_mul_stdCol_ne hu hv hne) (matMul_id_left (identityMat h) h h))
  have hz := matEq_trans eq (matKron_zero_left_local (identityMat h) one one h h)
  ipra_rw [one_mul h] at hz using [subst_matEq, subst_matMul, subst_rowBlock, subst_block, subst_zeroMat]
  ipra_rw [dim] using [subst_matEq, subst_matMul, subst_rowBlock, subst_block, subst_zeroMat]
  exact hz

/-- Reading row block `u` of `blockPowerAction U N h` multiplies row block `u` by `U^u`. -/
theorem rowBlock_blockPowerAction {U N h d u : PTm n}
    (hu : Γ ⊢[PRAAx] lt u N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] matEq (matMul (rowBlock N h u) (blockPowerAction U N h) h d d)
      (matMul (power U h u) (rowBlock N h u) h h d) h d := by
  apply matEq_of_blocks hh dim
  unfold blockEq
  ipra_enter [hv] with [hu, dim] using
    [subst_matEq, subst_matMul, subst_rowBlock, subst_blockPowerAction, subst_power, subst_block]
  ipra_scope v sh Δ
  let d' := sh d
  let h' := sh h
  let Ru := rowBlock (sh N) h' (sh u)
  let Bv := block (sh N) h' v
  let Uu := power (sh U) h' (sh u)
  let Uv := power (sh U) h' v
  have hL := ipra_chain matEq_trans [
    matMul_assoc Ru (blockPowerAction (sh U) (sh N) h') Bv h' d' d' h',
    matMul_congr_right Ru h' d' h' (blockPowerAction_block hv dim),
    matEq_symm (matMul_assoc Ru Bv Uv h' d' h' h')]
  have hR := matMul_assoc (Γ := Δ) Uu Ru Bv h' h' d' h'
  ipra_cases eq_or_ne (sh u) v as [heq, hne] with [hu, hv, dim, hL, hR]
  · have hB : _ ⊢[PRAAx] matEq Bv (block (sh N) h' (sh u)) d' h' :=
      RationalMatrixAlgebra.matEq_of_eq (block_congr_idx (sh N) h' heq.eqSymm)
    have hU : _ ⊢[PRAAx] matEq Uv Uu h' h' :=
      RationalMatrixAlgebra.matEq_of_eq (power_congr_exp (sh U) h' heq.eqSymm)
    exact ipra_chain matEq_trans [
      hL,
      matMul_congr_right (matMul Ru Bv h' d' h') h' h' h' hU,
      matMul_congr_left Uu h' h' h'
        (matEq_trans (matMul_congr_right Ru h' d' h' hB) (rowBlock_block_eq hu dim)),
      matMul_id_left Uu h' h',
      matEq_symm (matMul_id_right Uu h' h'),
      matMul_congr_right Uu h' h' h'
        (matEq_trans (matEq_symm (rowBlock_block_eq hu dim))
          (matMul_congr_right Ru h' d' h' (matEq_symm hB))),
      matEq_symm hR]
  · exact ipra_chain matEq_trans [
      hL,
      matMul_congr_left Uv h' h' h' (rowBlock_block_ne hu hv hne dim),
      matMul_zero_left h' h' h' Uv,
      matEq_symm (matMul_zero_right h' h' h' Uu),
      matMul_congr_right Uu h' h' h' (matEq_symm (rowBlock_block_ne hu hv hne dim)),
      matEq_symm hR]

private theorem blockPowerAction_identity {N h d : PTm n}
    (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] matEq (blockPowerAction (identityMat h) N h) (identityMat d) d d := by
  apply matEq_of_blocks hh dim
  unfold blockEq
  ipra_enter [hu] with [dim] using
    [subst_matEq, subst_matMul, subst_blockPowerAction, subst_identityMat, subst_block]
  ipra_scope u sh Δ
  let Bu := block (sh N) (sh h) u
  let d' := sh d
  let h' := sh h
  exact ipra_chain matEq_trans [
    blockPowerAction_block hu dim,
    matMul_congr_right Bu d' h' h' (power_eq_id u (matEq_refl (identityMat h') h' h')),
    matMul_id_right Bu d' h',
    matEq_symm (matMul_id_left Bu d' h')]

private theorem fixed_block_zero {U N h X u : PTm n}
    (hu1 : Γ ⊢[PRAAx] le one u) (hu : Γ ⊢[PRAAx] lt u N) (hh : Γ ⊢[PRAAx] le one h)
    (hfree : Γ ⊢[PRAAx] freePowers U h N)
    (fix : Γ ⊢[PRAAx] matEq (matMul (blockPowerAction U N h) X (N * h) (N * h) one) X (N * h) one) :
    Γ ⊢[PRAAx] matEq (matMul (rowBlock N h u) X h (N * h) one) (zeroMat h one) h one := by
  let m : PTm n := N * h
  let Xu := matMul (rowBlock N h u) X h m one
  have hUX : Γ ⊢[PRAAx] matEq (matMul (power U h u) Xu h h one) Xu h one :=
    ipra_chain matEq_trans [
      matEq_symm (matMul_assoc (power U h u) (rowBlock N h u) X h h m one),
      matMul_congr_left X h m one (matEq_symm (rowBlock_blockPowerAction hu hh (.eqRefl m))),
      matMul_assoc (rowBlock N h u) (blockPowerAction U N h) X h m m one,
      matMul_congr_right (rowBlock N h u) h m one fix]
  have hsub : Γ ⊢[PRAAx] matEq
      (matMul (matSub (power U h u) (identityMat h) h h) Xu h h one) (zeroMat h one) h one :=
    ipra_chain matEq_trans [
      matMul_sub_left (power U h u) (identityMat h) Xu h h one,
      matSub_congr_matEq hUX (matMul_id_left Xu h one),
      matSub_self Xu h one]
  have hdet := freePowers_at hfree hu1 hu
  exact ipra_chain matEq_trans [
    matEq_symm (matMul_id_left Xu h one),
    matMul_congr_left Xu h h one (matEq_symm (ratInv_mul_left _ h hdet)),
    matMul_assoc _ _ Xu h h h one,
    matMul_congr_right _ h h one hsub,
    matMul_zero_right h h one _]

private theorem id_sum_fixed_prefix {U N h X : PTm n} (k : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hfree : Γ ⊢[PRAAx] freePowers U h N)
    (fix : Γ ⊢[PRAAx] matEq (matMul (blockPowerAction U N h) X (N * h) (N * h) one) X (N * h) one) :
    let pid := pairT N (pairT h (identityMat h))
    let m := N * h
    Γ ⊢[PRAAx] le k N ⟶
      ((k ≐ zero ⟶ matEq (matMul (matSum blockPowerSummand k pid m) X m m one) (zeroMat m one) m one) ⋏
       (le one k ⟶ matEq (matMul (matSum blockPowerSummand k pid m) X m m one)
          (matMul (inclusion N h) (matMul (projection N h) X h m one) m h one) m one)) := by
  dsimp only
  ipra_binduct k using [subst_matEq, subst_matMul, subst_matSum, subst_zeroMat,
    subst_inclusion, RationalFirstBlock.subst_projection, subst_pairT, subst_identityMat]
  · ipra_enter [_h0]
    refine .andI (.impI ?_) (.impI ?_)
    · exact matEq_trans
        (matMul_congr_left X (N * h) (N * h) one (matSum_zero blockPowerSummand (pairT N (pairT h (identityMat h))) (N * h)))
        (matMul_zero_left (N * h) (N * h) one X)
    · exact lt_zero_absurd _ Prf.hyp0
  · ipra_step [ih] with [hh, hfree, fix] using [subst_matEq, subst_matMul, subst_matSum,
      subst_zeroMat, subst_inclusion, RationalFirstBlock.subst_projection, subst_pairT,
      subst_identityMat, RationalCyclicAction.subst_freePowers, subst_blockPowerAction]
    ipra_enter [hsk] with [ih, hh, hfree, fix] using [subst_matEq, subst_matMul, subst_matSum,
      subst_zeroMat, subst_inclusion, RationalFirstBlock.subst_projection, subst_pairT,
      subst_identityMat, RationalCyclicAction.subst_freePowers, subst_blockPowerAction]
    ipra_scope j sh Δ
    let m' := sh N * sh h
    let h' := sh h
    have hk : Δ ⊢[PRAAx] lt j (sh N) := hsk
    have hih := ih.impE (le_of_lt hk)
    have hstep := matSum_mul_succ (Γ := Δ) blockPowerSummand j
      (pairT (sh N) (pairT h' (identityMat h'))) m' (sh X) one
    have hterm := matEq_trans (Γ := Δ)
      (matMul_congr_left (sh X) m' m' one (summand_id_factor (sh N) h' j))
      (matMul_assoc (block (sh N) h' j) (rowBlock (sh N) h' j) (sh X) m' h' m' one)
    refine .andI (.impI (.botE _ (succ_ne_zero Prf.hyp0))) ?_
    ipra_enter [_h1]
    have hstep1 := hstep.wk (ψ := le one (succ j))
    have hterm1 := hterm.wk (ψ := le one (succ j))
    have hih1 := hih.wk (ψ := le one (succ j))
    have hk1' := hk.wk (ψ := le one (succ j))
    have hh1 := hh.wk (ψ := le one (succ j))
    have hfree1 := hfree.wk (ψ := le one (succ j))
    have fix1 := fix.wk (ψ := le one (succ j))
    ipra_rcases zero_or_succ j as hk0 | hkpos with [hih1, hk1', hh1, hfree1, fix1, hstep1, hterm1]
    · have hB0 : _ ⊢[PRAAx] matEq (block (sh N) h' j) (inclusion (sh N) h') m' h' :=
        RationalMatrixAlgebra.matEq_of_eq (block_congr_idx (sh N) h' hk0)
      have hR0 : _ ⊢[PRAAx] matEq (rowBlock (sh N) h' j) (projection (sh N) h') h' m' :=
        RationalMatrixAlgebra.matEq_of_eq (rowBlock_congr_idx (sh N) h' hk0)
      have hterm0 := ipra_chain matEq_trans [
        hterm1,
        matMul_congr_left (matMul (rowBlock (sh N) h' j) (sh X) h' m' one) m' h' one hB0,
        matMul_congr_right (inclusion (sh N) h') m' h' one
          (matMul_congr_left (sh X) h' m' one hR0)]
      exact ipra_chain matEq_trans [
        hstep1,
        matAdd_congr_matEq (hih1.andE₁.impE hk0) hterm0,
        matAdd_zero_left _ m' one]
    · have hk1 : _ ⊢[PRAAx] le one j :=
        le_congr (.eqRefl one) hkpos.eqSymm (Common.succ_le_succ (zero_le (pred j)))
      have hkill := fixed_block_zero hk1 hk1' hh1 hfree1 fix1
      exact ipra_chain matEq_trans [
        hstep1,
        matAdd_congr_matEq (hih1.andE₂.impE hk1)
          (matEq_trans hterm1
            (matEq_trans (matMul_congr_right (block (sh N) h' j) m' h' one hkill)
              (matMul_zero_right m' h' one (block (sh N) h' j)))),
        matAdd_zero_right _ m' one]

/-- Fixed-axis theorem for arbitrary degree `N ≥ 1`: under `freePowers U h N`, every
vector fixed by `blockPowerAction U N h` lies in the first block `inclusion N h`. -/
theorem blockPowerAction_axis {U N h d X : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (hfree : Γ ⊢[PRAAx] freePowers U h N)
    (fix : Γ ⊢[PRAAx] matEq (matMul (blockPowerAction U N h) X d d one) X d one) :
    Γ ⊢[PRAAx] matEq (matMul (inclusion N h) (matMul (projection N h) X h d one) d h one)
      X d one := by
  ipra_rw [dim] at fix using [subst_matEq, subst_matMul, subst_blockPowerAction]
  ipra_rw [dim] using [subst_matEq, subst_matMul, subst_inclusion, RationalFirstBlock.subst_projection]
  have hN_res := ((id_sum_fixed_prefix (U := U) (N := N) (h := h) (X := X) N hh hfree fix).impE
    (le_refl N)).andE₂.impE hN
  have hid := blockPowerAction_identity hh (.eqRefl (N * h))
  unfold blockPowerAction at hid
  exact ipra_chain matEq_trans [
    matEq_symm hN_res,
    matMul_congr_left X (N * h) (N * h) one hid,
    matMul_id_left X (N * h) one]

private theorem regRep_inRegAlg_mul {Eq eq h W Y : PTm n}
    (hAlg : Γ ⊢[PRAAx] isRatAlg Eq eq h) (hW : Γ ⊢[PRAAx] inRegAlg Eq eq h W) :
    Γ ⊢[PRAAx] matEq (regRep Eq h (matMul W Y h h one)) (matMul W (regRep Eq h Y) h h h) h h := by
  unfold inRegAlg at hW
  exact ipra_chain matEq_trans [
    regRep_congr_matEq (matMul_congr_left Y h h one hW),
    regRep_algMul Eq eq h (RationalStarAlgebraTraceForm.algCoords W eq h) Y hAlg,
    matMul_congr_left (regRep Eq h Y) h h h (matEq_symm hW)]

/-- Regular representation of a vector in block `s` acts as a degree-`N` block shift
by `regRep Eq h Y` with carry `B`. -/
theorem blockShift_regRep_block {Ep ep Eq eq B N h d s : PTm n} (Y : PTm n)
    (hs : Γ ⊢[PRAAx] lt s N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (halg_p : Γ ⊢[PRAAx] isCommRatAlg Ep ep d) (halg_q : Γ ⊢[PRAAx] isCommRatAlg Eq eq h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable Ep Eq B N h d) :
    Γ ⊢[PRAAx] shifts (regRep Ep d (matMul (block N h s) Y d h one))
      (regRep Eq h Y) B N h d s := by
  unfold shifts
  ipra_enter [hu] with [hs, hh, dim, halg_p, halg_q, htab] using
    [RationalBlockShift.subst_step, subst_regRep, subst_matMul, subst_block,
     RationalBlockCarry.subst_factor]
  apply RationalMatrixAlgebra.matEq_of_action
  unfold RationalMatrixAlgebra.sameAction
  ipra_enter [hc] with [hs, hh, dim, halg_p, halg_q, htab, hu] using
    [subst_matEq, subst_matMul, subst_regRep, subst_block,
     RationalBlockCarry.subst_factor, subst_stdCol, quo, rem]
  let Ep' := Syn.shift (Syn.shift Ep)
  let Eq' := Syn.shift (Syn.shift Eq)
  let B' := Syn.shift (Syn.shift B)
  let N' := Syn.shift (Syn.shift N)
  let h' := Syn.shift (Syn.shift h)
  let d' := Syn.shift (Syn.shift d)
  let s' := Syn.shift (Syn.shift s)
  let Y' := Syn.shift (Syn.shift Y)
  let u' : PTm (n + 1 + 1) := var 1
  let c' : PTm (n + 1 + 1) := var 0
  let k := u' * h' + c'
  have hk : _ ⊢[PRAAx] lt k d' := RationalFirstBlock.block_bound hu dim hc
  have hcol := block_standard hu dim hc
  have hqr := div_mod_unique_at (Common.pos_of_one_le hh) (congrAdd (mul_comm u' h') (.eqRefl c')) hc
  have hstep := step_at (isBlockShiftTable_at htab hk) hs
  unfold RationalBlockShift.step at hstep
  ipra_rw [hqr.andE₁, hqr.andE₂, add_comm u' s'] at hstep using
    [subst_matEq, subst_matMul, subst_block, RationalBlockCarry.subst_factor, subst_entry, quo, rem]
  refine matEq_trans
    (B := matMul (block N' h' (rem (s' + u') N'))
      (matMul (power B' h' (quo (s' + u') N'))
        (matMul (regRep Eq' h' Y') (stdCol h' c') h' h' one) h' h' one) d' h' one)
    ?_ (matEq_symm ?_)
  · exact ipra_chain matEq_trans [
      matMul_assoc _ _ _ d' d' h' one,
      matMul_congr_right _ d' d' one hcol,
      algMul_comm halg_p (matMul (block N' h' s') Y' d' h' one) (stdCol d' k),
      matMul_congr_left _ d' d' one (regRep_stdCol Ep' d' k hk),
      matEq_symm (matMul_assoc (entry Ep' k) (block N' h' s') Y' d' d' h' one),
      matMul_congr_left Y' d' h' one hstep,
      matMul_assoc (block N' h' (rem (s' + u') N')) _ Y' d' h' h' one,
      matMul_congr_right (block N' h' (rem (s' + u') N')) d' h' one (ipra_chain matEq_trans [
        matMul_assoc (power B' h' (quo (s' + u') N')) (entry Eq' c') Y' h' h' h' one,
        matMul_congr_right _ h' h' one (ipra_chain matEq_trans [
          matMul_congr_left Y' h' h' one (matEq_symm (regRep_stdCol Eq' h' c' hc)),
          algMul_comm halg_q (stdCol h' c') Y'])])]
  · exact ipra_chain matEq_trans [
      matMul_assoc _ _ _ d' h' h' one,
      matMul_congr_right _ d' h' one (matMul_assoc _ _ _ h' h' h' one)]

/-- First-block regular representation identity for any degree-`N` block-shift algebra. -/
theorem blockShift_firstBlock_regular {Ep ep Eq eq B N h d : PTm n} (Y : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (halg_p : Γ ⊢[PRAAx] isCommRatAlg Ep ep d) (halg_q : Γ ⊢[PRAAx] isCommRatAlg Eq eq h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable Ep Eq B N h d) :
    Γ ⊢[PRAAx] matEq (regRep Ep d (matMul (inclusion N h) Y d h one))
      (matKron (identityMat N) (regRep Eq h Y) N N h h) d d := by
  apply matEq_of_blocks hh dim
  unfold blockEq
  ipra_enter [hu] with [hN, hh, dim, halg_p, halg_q, htab] using
    [subst_matEq, subst_matMul, subst_regRep, subst_inclusion, subst_identityMat,
     subst_matKron, subst_block]
  ipra_scope u sh Δ
  have hshift := step_at (blockShift_regRep_block (s := zero) (sh Y) hN hh dim halg_p halg_q htab) hu
  have hu_dm := Division.div_mod_of_lt (Common.pos_of_one_le hN) hu
  unfold RationalBlockShift.step at hshift
  ipra_rw [zero_add u, hu_dm.andE₂, hu_dm.andE₁] at hshift using
    [subst_matEq, subst_matMul, subst_block, RationalBlockCarry.subst_factor, subst_regRep, subst_inclusion]
  have hL := matEq_trans hshift
    (matMul_congr_right _ _ _ _ (factor_zero _ _ _))
  have hk1 := ipra_chain matEq_trans [
    matMul_matKron (Γ := Δ) (identityMat (sh N)) (regRep (sh Eq) (sh h) (sh Y))
      (stdCol (sh N) u) (identityMat (sh h))
      (sh N) (sh N) one (sh h) (sh h) (sh h),
    matKron_congr_matEq (matMul_id_left _ _ _) (matMul_id_right _ _ _)]
  have hk2 := ipra_chain matEq_trans [
    matMul_matKron (Γ := Δ) (stdCol (sh N) u) (identityMat (sh h))
      (identityMat one) (regRep (sh Eq) (sh h) (sh Y))
      (sh N) one one (sh h) (sh h) (sh h),
    matKron_congr_matEq (matMul_id_right _ _ _) (matMul_id_left _ _ _)]
  have hk12 := matEq_trans hk1 (matEq_symm hk2)
  ipra_rw [one_mul (sh h)] at hk12 using [subst_matEq, subst_matMul, subst_block, subst_matKron, subst_identityMat, subst_regRep, subst_stdCol]
  have hR := matEq_trans hk12
    (matMul_congr_right _ _ _ _ (RationalMetricGraph.kron_one_left _ _ _))
  ipra_rw [dim] at hL using [subst_matEq, subst_matMul, subst_regRep, subst_inclusion, subst_block]
  ipra_rw [dim] using [subst_matEq, subst_matMul, subst_regRep, subst_inclusion, subst_block, subst_matKron, subst_identityMat]
  exact matEq_trans hL (matEq_symm hR)

/-- `blockPowerAction U N h` preserves multiplication in any degree-`N` block-shift algebra
when `U, B ∈ inRegAlg Eq eq h` and `U^N ≈ I_h`. -/
theorem blockShift_respects_blockPowerAction {Ep ep Eq eq B U N h d : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (halg_p : Γ ⊢[PRAAx] isCommRatAlg Ep ep d) (halg_q : Γ ⊢[PRAAx] isCommRatAlg Eq eq h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable Ep Eq B N h d)
    (hU_reg : Γ ⊢[PRAAx] inRegAlg Eq eq h U) (hB_reg : Γ ⊢[PRAAx] inRegAlg Eq eq h B)
    (hper : Γ ⊢[PRAAx] matEq (power U h N) (identityMat h) h h) :
    Γ ⊢[PRAAx] respects Ep (blockPowerAction U N h) d := by
  unfold respects
  ipra_enter [hj] with [hN, hh, dim, halg_p, halg_q, htab, hU_reg, hB_reg, hper] using
    [subst_matEq, subst_matMul, subst_regRep, subst_stdCol, subst_blockPowerAction,
     subst_isCommRatAlg, subst_isBlockShiftTable, subst_inRegAlg, subst_power, subst_identityMat]
  let Ep' := Syn.shift Ep
  let Eq' := Syn.shift Eq
  let eq' := Syn.shift eq
  let B' := Syn.shift B
  let U' := Syn.shift U
  let N' := Syn.shift N
  let h' := Syn.shift h
  let d' := Syn.shift d
  let S' := blockPowerAction U' N' h'
  let j' : PTm (n + 1) := var 0
  let s := quo j' h'
  let b := rem j' h'
  have hs : _ ⊢[PRAAx] lt s N' := kron_quo_lt (lt_congr (.eqRefl _) dim hj)
  have hcol_j := RationalBlockShift.standard (N := N') (h := h') (d := d') dim hh hj
  have hSj : _ ⊢[PRAAx] matEq (matMul S' (stdCol d' j') d' d' one)
      (matMul (block N' h' s) (matMul (power U' h' s) (stdCol h' b) h' h' one) d' h' one) d' one :=
    ipra_chain matEq_trans [
      matMul_congr_right S' d' d' one (matEq_symm hcol_j),
      matEq_symm (matMul_assoc S' (block N' h' s) (stdCol h' b) d' d' h' one),
      matMul_congr_left (stdCol h' b) d' h' one (blockPowerAction_block hs dim),
      matMul_assoc (block N' h' s) (power U' h' s) (stdCol h' b) d' h' h' one]
  have hreg_Sj := regRep_congr_matEq (E := Ep') hSj
  have hreg_j := regRep_stdCol Ep' d' j' hj
  have hshift_Y := blockShift_regRep_block (matMul (power U' h' s) (stdCol h' b) h' h' one)
    hs hh dim halg_p halg_q htab
  have hshift_j := isBlockShiftTable_at htab hj
  dsimp only [Ep', Eq', eq', B', U', N', h', d', S', j', s, b] at hreg_Sj hreg_j hshift_Y hshift_j
  apply matEq_of_blocks hh dim
  unfold blockEq
  ipra_enter [hu] with [hN, hh, dim, halg_q, hU_reg, hB_reg, hper, hreg_Sj, hreg_j, hshift_Y, hshift_j] using
    [subst_matEq, subst_matMul, subst_regRep, subst_stdCol, subst_blockPowerAction, subst_block,
     subst_entry, subst_power, subst_shifts, quo, rem,
     subst_isCommRatAlg, subst_inRegAlg, subst_identityMat]
  ipra_scope u sh Δ
  let Ep'' := sh (Syn.shift Ep)
  let Eq'' := sh (Syn.shift Eq)
  let eq'' := sh (Syn.shift eq)
  let B'' := sh (Syn.shift B)
  let U'' := sh (Syn.shift U)
  let N'' := sh (Syn.shift N)
  let h'' := sh (Syn.shift h)
  let d'' := sh (Syn.shift d)
  let S'' := blockPowerAction U'' N'' h''
  let s'' := quo (var 1) h''
  let b'' := rem (var 1) h''
  let q := quo (s'' + u) N''
  let r := rem (s'' + u) N''
  let Us := power U'' h'' s''
  let Uu := power U'' h'' u
  let Ur := power U'' h'' r
  let Bq := power B'' h'' q
  let Eb := entry Eq'' b''
  let Br := block N'' h'' r
  let Bu := block N'' h'' u
  let Yb := matMul Us (stdCol h'' b'') h'' h'' one
  let F_Y := factor B'' (regRep Eq'' h'' Yb) h'' q
  let F_j := factor B'' Eb h'' q
  have hdm_su := div_mod_at (x := s'' + u) (Common.pos_of_one_le hN)
  have hr : Δ ⊢[PRAAx] lt r N'' := hdm_su.andE₂
  have hb_lt : Δ ⊢[PRAAx] lt b'' h'' :=
    (div_mod_at (x := var 1) (Common.pos_of_one_le hh)).andE₂
  have hstep_Y := step_at hshift_Y hu
  have hstep_j := step_at hshift_j hu
  unfold RationalBlockShift.step at hstep_Y hstep_j
  have hUs_r := regular_power s'' halg_q.andE₁ hU_reg
  have hUr_r := regular_power r halg_q.andE₁ hU_reg
  have hBq_r := regular_power q halg_q.andE₁ hB_reg
  have hreg_Yb : Δ ⊢[PRAAx] matEq (regRep Eq'' h'' Yb) (matMul Us Eb h'' h'' h'') h'' h'' :=
    matEq_trans
      (regRep_inRegAlg_mul halg_q.andE₁ hUs_r)
      (matMul_congr_right Us h'' h'' h'' (regRep_stdCol Eq'' h'' b'' hb_lt))
  have hEb_r : Δ ⊢[PRAAx] inRegAlg Eq'' eq'' h'' Eb :=
    RationalStarAlgebraTraceForm.inRegAlg_congr_matEq
      (regRep_stdCol Eq'' h'' b'' hb_lt)
      (inRegAlg_regRep Eq'' eq'' h'' (stdCol h'' b'') halg_q.andE₁)
  have hpow_eq : Δ ⊢[PRAAx] matEq (matMul Us Uu h'' h'' h'') Ur h'' h'' := by
    have hp1 : Δ ⊢[PRAAx] matEq (matMul Us Uu h'' h'' h'') (power U'' h'' (s'' + u)) h'' h'' :=
      matEq_symm (power_add U'' h'' s'' u)
    have hp2 : Δ ⊢[PRAAx] matEq (power U'' h'' (s'' + u)) (power U'' h'' (N'' * q + r)) h'' h'' :=
      RationalMatrixAlgebra.matEq_of_eq (power_congr_exp U'' h'' hdm_su.andE₁)
    have hp3 : Δ ⊢[PRAAx] matEq (power U'' h'' (N'' * q + r))
        (matMul (power U'' h'' (N'' * q)) Ur h'' h'' h'') h'' h'' :=
      power_add U'' h'' (N'' * q) r
    have hp4a : Δ ⊢[PRAAx] matEq (power U'' h'' (N'' * q)) (power U'' h'' (q * N'')) h'' h'' :=
      RationalMatrixAlgebra.matEq_of_eq (power_congr_exp U'' h'' (mul_comm N'' q))
    have hp4b : Δ ⊢[PRAAx] matEq (power U'' h'' (q * N'')) (power (power U'' h'' N'') h'' q) h'' h'' :=
      matEq_symm (power_mul U'' h'' N'' q)
    have hp4c : Δ ⊢[PRAAx] matEq (power (power U'' h'' N'') h'' q) (identityMat h'') h'' h'' :=
      power_eq_id q hper
    have hp4 : Δ ⊢[PRAAx] matEq (matMul (power U'' h'' (N'' * q)) Ur h'' h'' h'') Ur h'' h'' :=
      matEq_trans (matMul_congr_left Ur h'' h'' h'' (matEq_trans hp4a (matEq_trans hp4b hp4c)))
        (matMul_id_left Ur h'' h'')
    exact matEq_trans hp1 (matEq_trans hp2 (matEq_trans hp3 hp4))
  have hmid : Δ ⊢[PRAAx] matEq
      (matMul (matMul Bq (matMul Us Eb h'' h'' h'') h'' h'' h'') Uu h'' h'' h'')
      (matMul Ur (matMul Bq Eb h'' h'' h'') h'' h'' h'') h'' h'' :=
    ipra_chain matEq_trans [
      matMul_congr_left Uu h'' h'' h'' (matMul_congr_right Bq h'' h'' h''
        (regular_comm halg_q hUs_r hEb_r)),
      matMul_assoc Bq (matMul Eb Us h'' h'' h'') Uu h'' h'' h'' h'',
      matMul_congr_right Bq h'' h'' h'' (ipra_chain matEq_trans [
        matMul_assoc Eb Us Uu h'' h'' h'' h'',
        matMul_congr_right Eb h'' h'' h'' hpow_eq]),
      matEq_symm (matMul_assoc Bq Eb Ur h'' h'' h'' h''),
      regular_comm halg_q
        (RationalStarAlgebraTraceForm.inRegAlg_mul halg_q.andE₁ hBq_r hEb_r)
        hUr_r]
  have hL_part : Δ ⊢[PRAAx] matEq
      (matMul (matMul (regRep Ep'' d'' (matMul S'' (stdCol d'' (var 1)) d'' d'' one)) S'' d'' d'' d'') Bu d'' d'' h'')
      (matMul Br (matMul (matMul Bq (matMul Us Eb h'' h'' h'') h'' h'' h'') Uu h'' h'' h'') d'' h'' h'') d'' h'' :=
    ipra_chain matEq_trans [
      matMul_congr_left Bu d'' d'' h'' (matMul_congr_left S'' d'' d'' d'' hreg_Sj),
      matMul_assoc (regRep Ep'' d'' (matMul (block N'' h'' s'') Yb d'' h'' one)) S'' Bu d'' d'' d'' h'',
      matMul_congr_right (regRep Ep'' d'' (matMul (block N'' h'' s'') Yb d'' h'' one)) d'' d'' h''
        (blockPowerAction_block hu dim),
      matEq_symm (matMul_assoc (regRep Ep'' d'' (matMul (block N'' h'' s'') Yb d'' h'' one)) Bu Uu d'' d'' h'' h''),
      matMul_congr_left Uu d'' h'' h'' hstep_Y,
      matMul_assoc Br F_Y Uu d'' h'' h'' h'',
      matMul_congr_right Br d'' h'' h'' (matMul_congr_left Uu h'' h'' h''
        (matMul_congr_right Bq h'' h'' h'' hreg_Yb))]
  have hR_part : Δ ⊢[PRAAx] matEq
      (matMul (matMul S'' (regRep Ep'' d'' (stdCol d'' (var 1))) d'' d'' d'') Bu d'' d'' h'')
      (matMul Br (matMul Ur (matMul Bq Eb h'' h'' h'') h'' h'' h'') d'' h'' h'') d'' h'' :=
    ipra_chain matEq_trans [
      matMul_congr_left Bu d'' d'' h'' (matMul_congr_right S'' d'' d'' d'' hreg_j),
      matMul_assoc S'' (entry Ep'' (var 1)) Bu d'' d'' d'' h'',
      matMul_congr_right S'' d'' d'' h'' hstep_j,
      matEq_symm (matMul_assoc S'' Br F_j d'' d'' h'' h''),
      matMul_congr_left F_j d'' h'' h'' (blockPowerAction_block hr dim),
      matMul_assoc Br Ur F_j d'' h'' h'' h'']
  exact matEq_trans hL_part (matEq_trans (matMul_congr_right Br d'' h'' h'' hmid) (matEq_symm hR_part))

end AlgebraicIdentities

section Packaging

/-- `CyclicFixedAxis` for any degree-`N` block-shift extension `p / q` under
`blockPowerAction U N q.d = diag(I_{q.d}, U, ..., U^{N-1})`. -/
theorem blockShift_cyclicFixedAxis
    {M : PRAModel} {x : M.V} {p q : OrderProgram} {B U N : PTm 1}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (dim : (p.d ≐ N * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable p.E q.E B N q.d p.d ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d N ∈ theory M x) :
    CyclicFixedAxis M x p q (blockPowerAction U N q.d) N := by
  let S := blockPowerAction U N q.d
  have hh : le one q.d ∈ theory M x := ipra_fact [ord_q] => ord_q.andE₂.andE₂.andE₂.andE₂
  have hS_unit : matEq (matMul S p.e p.d p.d one) p.e p.d one ∈ theory M x :=
    ipra_fact [hN, hh, dim, unit_p] =>
      matEq_trans (matMul_congr_right S p.d p.d one unit_p)
        (matEq_trans (blockPowerAction_fixes_unit hN hh dim) (matEq_symm unit_p))
  have hI_unit : matEq (matMul (inclusion N q.d) q.e p.d q.d one) p.e p.d one ∈ theory M x :=
    ipra_fact [hN, hh, dim, unit_p, unit_q] =>
      matEq_trans (matMul_congr_right (inclusion N q.d) p.d q.d one unit_q)
        (matEq_trans (inclusion_stdCol_zero hN hh dim) (matEq_symm unit_p))
  have hgen : UnitalTransport M x p p S :=
    ⟨ord_p, ord_p, ipra_fact [dim, hcyc] => blockPowerAction_integer hcyc.andE₂.andE₁ dim, hS_unit⟩
  refine ⟨hgen, ord_q, hN, dim,
    ipra_fact [hN, hh, dim, ord_p, ord_q, htab, hB, hcyc] =>
      blockShift_respects_blockPowerAction hN hh dim ord_p.andE₁.andE₁ ord_q.andE₁.andE₁
        htab hcyc.andE₁ hB hcyc.andE₂.andE₂.andE₁,
    ipra_fact [hh, dim, hcyc] =>
      blockPowerAction_period hh dim hcyc.andE₂.andE₂.andE₁,
    hI_unit,
    fun Y => ipra_fact [hN, hh, dim, ord_p, ord_q, htab] =>
      blockShift_firstBlock_regular Y hN hh dim ord_p.andE₁.andE₁ ord_q.andE₁.andE₁ htab,
    fun {X} _ fix => ipra_fact [hN, hh, dim, hcyc, fix] =>
      blockPowerAction_axis hN hh dim hcyc.andE₂.andE₂.andE₂ fix⟩

/-- `CyclicInclusion` for any degree-`N` block-shift extension `p / q`. -/
theorem blockShift_cyclicInclusion
    {M : PRAModel} {x : M.V} {p q : OrderProgram} {B U N : PTm 1}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (dim : (p.d ≐ N * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable p.E q.E B N q.d p.d ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d N ∈ theory M x) :
    CyclicInclusion M x p q (blockPowerAction U N q.d)
      (projection N q.d) (inclusion N q.d) N :=
  (blockShift_cyclicFixedAxis ord_p ord_q hN dim unit_p unit_q htab hB hcyc).included

/-- `RelativeNorm` for any degree-`N` block-shift extension `p / q`. -/
theorem blockShift_relativeNorm
    {M : PRAModel} {x : M.V} {p q : OrderProgram} {B U N : PTm 1}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (dim : (p.d ≐ N * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable p.E q.E B N q.d p.d ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d N ∈ theory M x) :
    RelativeNorm M x p.enlarged q.enlarged
      (cyclicReader p q (transportMatrix p p (blockPowerAction U N q.d)) (projection N q.d) N) N :=
  (blockShift_cyclicFixedAxis ord_p ord_q hN dim unit_p unit_q htab hB hcyc).relativeNorm

/-- Unconditional upper bound `(maximalCyclicQuotient p q S P N).card ≤ N`. -/
theorem blockShift_maximalCyclicQuotient_card_le
    {M : PRAModel} {x : M.V} {p q : OrderProgram} {B U N : PTm 1}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (dim : (p.d ≐ N * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable p.E q.E B N q.d p.d ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d N ∈ theory M x) :
    le (maximalCyclicQuotient p q (blockPowerAction U N q.d)
      (projection N q.d) N).card N ∈ theory M x :=
  (blockShift_cyclicInclusion ord_p ord_q hN dim unit_p unit_q htab hB hcyc).maximalCyclicQuotient_card_le
    (ipra_fact [hN, dim] => blockPowerAction_firstBlock hN dim)

/-- Exact equality `(maximalCyclicQuotient p q S P N).card ≐ N` from any matching lower bound. -/
theorem blockShift_maximalCyclicQuotient_card_eq
    {M : PRAModel} {x : M.V} {p q : OrderProgram} {B U N : PTm 1}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (dim : (p.d ≐ N * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable p.E q.E B N q.d p.d ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d N ∈ theory M x)
    (hlow : le N (maximalCyclicQuotient p q (blockPowerAction U N q.d)
      (projection N q.d) N).card ∈ theory M x) :
    ((maximalCyclicQuotient p q (blockPowerAction U N q.d)
      (projection N q.d) N).card ≐ N) ∈ theory M x :=
  (blockShift_cyclicInclusion ord_p ord_q hN dim unit_p unit_q htab hB hcyc).maximalCyclicQuotient_card_eq
    (ipra_fact [hN, dim] => blockPowerAction_firstBlock hN dim) hlow

/-- Exact equality `(maximalCyclicQuotient p q S P N).card ≐ N` combining the upper bound
with `CyclicInclusion.index_of_base_rows`. -/
theorem blockShift_maximalCyclicQuotient_card_eq_of_base_rows
    {M : PRAModel} {x : M.V} {p q : OrderProgram} {B U N A_s C_s r_s m β J B_r H T : PTm 1}
    {V₁ V₂ : PTm 2}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (dim : (p.d ≐ N * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable p.E q.E B N q.d p.d ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d N ∈ theory M x)
    (f : Separates M x p.enlarged.E (transportMatrix p p (blockPowerAction U N q.d))
      p.d N A_s C_s r_s)
    (dim2 : (p.d ≐ two * (N * m)) ∈ theory M x)
    (count : le two (N * m) ∈ theory M x)
    (b : le one B_r ∈ theory M x)
    (j : le one J ∈ theory M x)
    (live : neg (matEq (matMul β q.e one q.d one) (zeroMat one one) one one) ∈ theory M x) :
    let S := blockPowerAction U N q.d
    let I := inclusion N q.d
    let S' := transportMatrix p p S
    let D := p.d * orbitHeightBound S' p.d N
    let J' := two * J * D
    let B' := two * B_r * D * D
    let W := relativeTrace p q S (projection N q.d) N
    let τ := matMul β W one q.d p.d
    let F := q.d * (H * succ (RationalEntryHeight.height W q.d p.d))
    let Z := p.d * (F * p.enlarged.D) + (N * m) * B'
    let t := pairingThreshold p.enlarged (RationalFunctionalPairing.form p.enlarged.E p.d τ) J' Z T
    let s := PeakPlan.choose p.enlarged (N * m) J' B' t
    let Q := s.Q (N * m) B'
    let G := (PlaceRows.orbit V₁ V₂ S' p.d).matrix p.d m
    (∀ k, lt k m ∈ theory M x → GaussianRowTest M x p.enlarged
      (inst2 V₁ k (var 0)) (inst2 V₂ k (var 0)) Q (J * Q) (Q * B_r)) →
    RationalEmbeddedLength.entries (matSub (scaleMat (natCode Q) β one q.d)
      (matMul (RationalSignedTranspose.evenPrefix G p.d m)
        (RationalCosetCode.factorMatrix p.basis I p.d q.d) one p.d q.d)
      one q.d) one q.d H ∈ theory M x →
    ((maximalCyclicQuotient p q S (projection N q.d) N).card ≐ N) ∈ theory M x := by
  intro S I S' D J' B' W τ F Z t s Q G base trace
  have c := blockShift_cyclicInclusion ord_p ord_q hN dim unit_p unit_q htab hB hcyc
  have orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x :=
    ipra_fact [hN, dim] => blockPowerAction_firstBlock hN dim
  have hlow := c.index_of_base_rows f orig dim2 count b j live T V₁ V₂ base trace
  exact c.maximalCyclicQuotient_card_eq orig hlow

/-- `SelectedProjection` pairing a base `NormTag` `F₀` with the relative-norm coset reader
on any degree-`N` block-shift extension `p / q`. -/
theorem blockShift_residueOrbit_selectedProjection
    {M : PRAModel} {x : M.V} {p q : OrderProgram} {B U N k_p k_q r B₀ : PTm 1} {F₀ : PTm 2}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (dim : (p.d ≐ N * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable p.E q.E B N q.d p.d ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d N ∈ theory M x)
    (pres_p : ClassPresentations M x p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k_p)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T m : PTm 1},
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B₀) m ∈ theory M x →
      (gcd r m ≐ one) ∈ theory M x ∧ (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x) :
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N q.d)) (projection N q.d) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    q.SelectedProjection p M x
      (classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀)
      (orbitReader p.enlarged q.enlarged W k_q) B₀ N :=
  (blockShift_cyclicInclusion ord_p ord_q hN dim unit_p unit_q htab hB hcyc).residueOrbit_selectedProjection
    (ipra_fact [hN, dim] => blockPowerAction_firstBlock hN dim)
    pres_p pres_q t hr htag_one

/-- Cardinality bound `card ≤ N` for the `NormTag × orbitReader` image on `q.enlarged`
for any degree-`N` block-shift extension `p / q`. -/
theorem blockShift_residueOrbit_card_le
    {M : PRAModel} {x : M.V} {p q : OrderProgram} {B U N k_p k_q r B₀ : PTm 1} {F₀ : PTm 2}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (dim : (p.d ≐ N * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable p.E q.E B N q.d p.d ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d N ∈ theory M x)
    (pres_p : ClassPresentations M x p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k_p)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T m : PTm 1},
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B₀) m ∈ theory M x →
      (gcd r m ≐ one) ∈ theory M x ∧ (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x) :
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N q.d)) (projection N q.d) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    le (q.enlarged.tagImage
      (classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀)
      (orbitReader p.enlarged q.enlarged W k_q)).card N ∈ theory M x :=
  (blockShift_cyclicInclusion ord_p ord_q hN dim unit_p unit_q htab hB hcyc).residueOrbit_card_le
    (ipra_fact [hN, dim] => blockPowerAction_firstBlock hN dim)
    pres_p pres_q t hr htag_one

end Packaging

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

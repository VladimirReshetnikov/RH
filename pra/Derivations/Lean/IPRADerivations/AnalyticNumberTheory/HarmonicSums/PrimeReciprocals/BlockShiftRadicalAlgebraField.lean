import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutingBasis
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSubfieldCriterion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalInjectiveRetraction
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicBlockShiftFixedAxis
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicLagrangeSeparabilityFilter

/-! # Commutative algebra, ambient-field test, and order data for block-shift radical tables

Generalizes the field and algebra criteria from `RH-BALANCED-GENERATORS.md`
("A field test using a larger ambient field") to arbitrary degree-`N`
block-shift multiplication tables `isBlockShiftTable E F B N h d`
(`d ≐ N * h`, with regular wrap carry `B ∈ inRegAlg F (stdCol h zero) h`):

1. **Section 1 (Commutative algebra and integrality)**:
   - `blockColEq`, `blockColEq_at`, `matEq_of_blockColEq`.
   - `blockShift_isAlgRightUnit`, `blockShift_isAlgComm`, and `blockShift_isCommRatAlg`
     (via `RationalBlockShift.commute` and `RationalCommutingBasis.algebra`).
   - `integer_stdCol`, `integer_block`, and `blockShift_integerBasis`.
2. **Section 2 (Rectangular ambient-root embedding and `isRatField` / `orderData`)**:
   - `radicalEmbedSummand`, `radicalAmbientEmbed W J₀ N h r d := ∑_{s < N} (W^s J₀) · rowBlock N h s`.
   - `radicalAmbientEmbed_block` and `radicalAmbientEmbed_unit`.
   - `transportAt_of_basis` (via `matEq_of_action` and `algMul_comm`).
   - `radicalAmbientEmbed_transport_basis` and `radicalAmbientEmbed_transportAt`.
   - `blockShift_isRatField_of_ambient_retraction`,
     `blockShift_isRatField_of_ambient_injective` (via
     `RationalInnerInverse.left_inverse_of_injective`), and
     `blockShift_orderData_of_ambient_injective`.

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.RationalArgmin (subst_rationalEq)
open LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant (isRatField subst_isRatField)
open LeanProofs.IPRA.Analysis.RationalBlockCarry (factor subst_factor factor_zero)
open LeanProofs.IPRA.Analysis.RationalBlockShift (shifts subst_shifts step_at)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd subst_matAdd matAdd_congr_matEq matAdd_zero_left matAdd_zero_right
   matMul_zero_left matMul_zero_right zeroMat subst_zeroMat)
open LeanProofs.IPRA.Analysis.RationalCyclicAction
  (commutes subst_commutes power subst_power power_zero power_succ power_add
   commute_power interchange)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (block subst_block block_standard)
open LeanProofs.IPRA.Analysis.RationalGreedySubspaceSelection
  (matSum subst_matSum matSum_zero matSum_succ)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerBasis subst_integerBasis integerRect subst_integerRect integer_at
   integer_identity integer_kron integer_mul integer_power integer_zero)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
  (basisBound basis_bound orderData)
open LeanProofs.IPRA.Analysis.RationalKroneckerProduct (kron_quo_lt)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (cell_congr identityMat subst_identityMat matEq subst_matEq matEq_of_eq matEq_refl
   matEq_symm matEq_trans matMul subst_matMul matMul_assoc matMul_congr_left matMul_congr_right
   matMul_id_left matMul_id_right matEq_of_action sameAction subst_sameAction)
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity (matMul_add_right)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right)
open LeanProofs.IPRA.Analysis.RationalOrthogonalBasis (vecZero)
open LeanProofs.IPRA.Analysis.RationalRegularTransport
  (transportAt subst_transportAt field_of_transport)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algCoords subst_algCoords inRegAlg subst_inRegAlg isAlgComm subst_isAlgComm
   isAlgRightUnit subst_isAlgRightUnit isCommRatAlg subst_isCommRatAlg isRatAlg
   isRatAlg_rightUnit_at matMul_stdCol regRep subst_regRep regRep_add regRep_comm
   regRep_congr_matEq regRep_scale regRep_stdCol regRep_zero stdCol subst_stdCol)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

-- ============================================================================
-- Section 1: Commutative algebra and integrality for block-shift tables
-- ============================================================================

section BlockShiftAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Object-level formula asserting that two `r × d` matrices agree on every
column block `block N h u` (`u < N`). -/
def blockColEq (A B N h r d : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq
      (matMul (Syn.shift A) (block (Syn.shift N) (Syn.shift h) (var 0))
        (Syn.shift r) (Syn.shift d) (Syn.shift h))
      (matMul (Syn.shift B) (block (Syn.shift N) (Syn.shift h) (var 0))
        (Syn.shift r) (Syn.shift d) (Syn.shift h))
      (Syn.shift r) (Syn.shift h))

ipra_subst blockColEq [subst_matEq, subst_matMul, subst_block, Syn.subst_shift, Syn.shift_subst]

theorem blockColEq_at {A B N h r d u : PTm n}
    (heq : Γ ⊢[PRAAx] blockColEq A B N h r d) (hu : Γ ⊢[PRAAx] lt u N) :
    Γ ⊢[PRAAx] matEq (matMul A (block N h u) r d h) (matMul B (block N h u) r d h) r h := by
  ipra_elim heq at u with [hu] using [blockColEq, subst_matEq, subst_matMul, subst_block]

/-- Equality of `r × d` matrices (`d ≐ N * h`, `h ≥ 1`) follows from agreement
on every block inclusion `block N h u` (`u < N`). -/
theorem matEq_of_blockColEq {A B N h r d : PTm n}
    (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (hblk : Γ ⊢[PRAAx] blockColEq A B N h r d) :
    Γ ⊢[PRAAx] matEq A B r d := by
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hj] with [hh, dim, hblk] using
    [subst_matEq, subst_matMul, subst_stdCol, subst_blockColEq, InductTactics.subst_one]
  ipra_scope j sh Δ
  have hstd := RationalBlockShift.standard (Γ := Δ) dim hh hj
  have hqu := kron_quo_lt (lt_congr (.eqRefl j) dim hj)
  have hbu := blockColEq_at hblk hqu
  exact ipra_chain matEq_trans [
    matMul_congr_right (sh A) (sh r) (sh d) one (matEq_symm hstd),
    matEq_symm (matMul_assoc (sh A) (block (sh N) (sh h) (quo j (sh h)))
      (stdCol (sh h) (rem j (sh h))) (sh r) (sh d) (sh h) one),
    matMul_congr_left (stdCol (sh h) (rem j (sh h))) (sh r) (sh h) one hbu,
    matMul_assoc (sh B) (block (sh N) (sh h) (quo j (sh h)))
      (stdCol (sh h) (rem j (sh h))) (sh r) (sh d) (sh h) one,
    matMul_congr_right (sh B) (sh r) (sh d) one hstd]

private theorem block_congr_idx_r (N h : PTm n) {a b : PTm n} (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] block N h a ≐ block N h b :=
  RewriteTactics.eqCongrPairs_of_eq (block (var 1) (var 2) (var 0))
    ![⟨a, b, hab⟩, ⟨N, N, .eqRefl N⟩, ⟨h, h, .eqRefl h⟩]
    (by simp only [subst_block, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])
    (by simp only [subst_block, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])

private theorem factor_congr_exp_r (B X h : PTm n) {a b : PTm n} (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] factor B X h a ≐ factor B X h b :=
  RewriteTactics.eqCongrPairs_of_eq (factor (var 1) (var 2) (var 3) (var 0))
    ![⟨a, b, hab⟩, ⟨B, B, .eqRefl B⟩, ⟨X, X, .eqRefl X⟩, ⟨h, h, .eqRefl h⟩]
    (by simp only [subst_factor, Syn.subst_var, Matrix.cons_val])
    (by simp only [subst_factor, Syn.subst_var, Matrix.cons_val])

private theorem power_congr_exp_r (U h : PTm n) {a b : PTm n} (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] power U h a ≐ power U h b :=
  RewriteTactics.eqCongrPairs_of_eq (power (var 1) (var 2) (var 0))
    ![⟨a, b, hab⟩, ⟨U, U, .eqRefl U⟩, ⟨h, h, .eqRefl h⟩]
    (by simp only [subst_power, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])
    (by simp only [subst_power, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])

private theorem stdCol_congr_idx (d : PTm n) {a b : PTm n} (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] stdCol d a ≐ stdCol d b :=
  RewriteTactics.eqCongrPairs_of_eq (stdCol (var 1) (var 0))
    ![⟨a, b, hab⟩, ⟨d, d, .eqRefl d⟩]
    (by simp only [subst_stdCol, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one])
    (by simp only [subst_stdCol, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one])

private theorem inst2_congr_first_r (f : PTm 2) {a b : PTm n} (y : PTm n)
    (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] inst2 f a y ≐ inst2 f b y :=
  RewriteTactics.eqCongrPairs_of_eq f ![⟨a, b, hab⟩, ⟨y, y, .eqRefl y⟩]
    (by simp only [inst2]; congr 1; funext i; fin_cases i <;> rfl)
    (by simp only [inst2]; congr 1; funext i; fin_cases i <;> rfl)

private def rectSumStart : PTm 1 :=
  let z := sndT (var 0)
  zeroMat (fstT z) (sndT z)

private def rectSumNext (F : PTm 2) : PTm 3 :=
  let p := var 2
  let k := var 0
  let acc := var 1
  let y := fstT p
  let r := fstT (sndT p)
  let c := sndT (sndT p)
  matAdd acc (inst2 F k y) r c

/-- Rectangular `r × c` matrix sum `∑_{j < k} inst2 F j y` via `rec2`. -/
def rectMatSum (F : PTm 2) (k y r c : PTm n) : PTm n :=
  ap2 (rec2 rectSumStart (rectSumNext F)) k (pairT y (pairT r c))

@[simp] theorem subst_rectMatSum {m : ℕ} (σ : Fin n → PTm m) (F : PTm 2) (k y r c : PTm n) :
    Syn.subst σ (rectMatSum F k y r c) =
      rectMatSum F (Syn.subst σ k) (Syn.subst σ y) (Syn.subst σ r) (Syn.subst σ c) := by
  simp only [rectMatSum, subst_ap2, subst_pairT]

theorem rectMatSum_zero (F : PTm 2) (y r c : PTm n) :
    Γ ⊢[PRAAx] rectMatSum F zero y r c ≐ zeroMat r c := by
  have h0 := rec2_zero (Γ := Γ) rectSumStart (rectSumNext F) (pairT y (pairT r c))
  refine h0.eqTrans ?_
  simp only [rectSumStart, subst_zeroMat, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  ipra_pair_simp using [subst_zeroMat]

theorem rectMatSum_succ (F : PTm 2) (k y r c : PTm n) :
    Γ ⊢[PRAAx] rectMatSum F (succ k) y r c ≐
      matAdd (rectMatSum F k y r c) (inst2 F k y) r c := by
  let p := pairT y (pairT r c)
  have hs := rec2_succ (Γ := Γ) rectSumStart (rectSumNext F) k p
  refine hs.eqTrans ?_
  set_option linter.unusedSimpArgs false in
  simp only [rectSumNext, subst_matAdd, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val, p]
  ipra_pair_simp using [subst_matAdd, subst_inst2]

attribute [irreducible] rectSumStart rectSumNext rectMatSum

private theorem rectMatSum_mul_succ_r (F : PTm 2) (j y r d B c : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (rectMatSum F (succ j) y r d) B r d c)
      (matAdd (matMul (rectMatSum F j y r d) B r d c)
        (matMul (inst2 F j y) B r d c) r c) r c :=
  matEq_trans
    (matMul_congr_left B r d c (matEq_of_eq (rectMatSum_succ F j y r d)))
    (RationalMatrixDistributivity.matMul_add_left (rectMatSum F j y r d) (inst2 F j y) B r d c)

private theorem commutes_entry_symm {F u h j₁ j₂ : PTm n}
    (commF : Γ ⊢[PRAAx] isCommRatAlg F u h)
    (hj₁ : Γ ⊢[PRAAx] lt j₁ h) (hj₂ : Γ ⊢[PRAAx] lt j₂ h) :
    Γ ⊢[PRAAx] commutes (entry F j₁) (entry F j₂) h := by
  have h1 := regRep_stdCol F h j₁ hj₁
  have h2 := regRep_stdCol F h j₂ hj₂
  have hc := regRep_comm F u h (stdCol h j₁) (stdCol h j₂) commF
  exact ipra_chain matEq_trans [
    matMul_congr_left (entry F j₂) h h h (matEq_symm h1),
    matMul_congr_right (regRep F h (stdCol h j₁)) h h h (matEq_symm h2),
    hc,
    matMul_congr_left (regRep F h (stdCol h j₁)) h h h h2,
    matMul_congr_right (entry F j₂) h h h h1]

private theorem commutes_entry_inRegAlg {F u h B j : PTm n}
    (commF : Γ ⊢[PRAAx] isCommRatAlg F u h)
    (hB : Γ ⊢[PRAAx] inRegAlg F u h B)
    (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] commutes (entry F j) B h := by
  have h1 := regRep_stdCol F h j hj
  have hc := regRep_comm F u h (stdCol h j) (algCoords B u h) commF
  exact ipra_chain matEq_trans [
    matMul_congr_left B h h h (matEq_symm h1),
    matMul_congr_right (regRep F h (stdCol h j)) h h h hB,
    hc,
    matMul_congr_left (regRep F h (stdCol h j)) h h h (matEq_symm hB),
    matMul_congr_right B h h h h1]

/-- Right-unit law `isAlgRightUnit E (stdCol d zero) d` for any block-shift table
over a base algebra with unit `stdCol h zero`. -/
theorem blockShift_isAlgRightUnit {E F B N h d : PTm n}
    (commF : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d) :
    Γ ⊢[PRAAx] isAlgRightUnit E (stdCol d zero) d := by
  unfold isAlgRightUnit
  ipra_enter [hk] with [commF, hN, hh, dim, htab] using
    [subst_matEq, subst_algCoords, subst_entry, subst_stdCol, subst_isCommRatAlg,
     subst_isBlockShiftTable, InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
  ipra_scope k sh Δ
  let E' := sh E
  let F' := sh F
  let B' := sh B
  let N' := sh N
  let h' := sh h
  let d' := sh d
  let s := quo k h'
  let j := rem k h'
  have hdm := div_mod_at (Γ := Δ) (x := k) (Common.pos_of_one_le hh)
  have hj : Δ ⊢[PRAAx] lt j h' := hdm.andE₂
  have hs : Δ ⊢[PRAAx] lt s N' := kron_quo_lt (lt_congr (.eqRefl k) dim hk)
  have hqr := Order.no_carry (Γ := Δ) (N := N') (x := s + zero)
    (lt_congr (add_zero s).eqSymm (.eqRefl N') hs)
  have hstep := step_at (isBlockShiftTable_at htab hk) hN
  have hunit_d := inclusion_stdCol_zero hN hh dim
  have hfac := ipra_chain matEq_trans [
    matEq_of_eq (factor_congr_exp_r B' (entry F' j) h' hqr.andE₁),
    factor_zero B' (entry F' j) h']
  have hblk := matEq_of_eq (M := d') (N := h') (block_congr_idx_r N' h' (hqr.andE₂.eqTrans (add_zero s)))
  have hbase : Δ ⊢[PRAAx] matEq (matMul (entry F' j) (stdCol h' zero) h' h' one)
      (stdCol h' j) h' one := isRatAlg_rightUnit_at commF.andE₁ hj
  have hstd := block_standard (Γ := Δ) hs dim hj
  have hback : Δ ⊢[PRAAx] s * h' + j ≐ k :=
    (congrAdd (mul_comm s h') (.eqRefl j)).eqTrans hdm.andE₁.eqSymm
  exact ipra_chain matEq_trans [
    matMul_congr_right (entry E' k) d' d' one (matEq_symm hunit_d),
    matEq_symm (matMul_assoc (entry E' k) (block N' h' zero) (stdCol h' zero) d' d' h' one),
    matMul_congr_left (stdCol h' zero) d' h' one hstep,
    matMul_assoc _ _ (stdCol h' zero) d' h' h' one,
    matMul_congr_left (matMul _ (stdCol h' zero) h' h' one) d' h' one hblk,
    matMul_congr_right (block N' h' s) d' h' one
      (matEq_trans (matMul_congr_left (stdCol h' zero) h' h' one hfac) hbase),
    hstd,
    matEq_of_eq (stdCol_congr_idx d' hback)]

/-- Pairwise basis commutativity `isAlgComm E d` for any block-shift table over a
commutative base algebra with regular wrap carry `B`. -/
theorem blockShift_isAlgComm {E F B N h d : PTm n}
    (commF : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d)
    (hB : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h B) :
    Γ ⊢[PRAAx] isAlgComm E d := by
  unfold isAlgComm
  ipra_enter [hu, hv] with [commF, hN, hh, dim, htab, hB] using
    [subst_matEq, subst_matMul, subst_entry, subst_commutes, subst_isCommRatAlg,
     subst_isBlockShiftTable, subst_inRegAlg, subst_stdCol, ConciseIPRA.PTm.subst_zero]
  ipra_scope [u, v] sh Δ
  have hdu := (div_mod_at (Γ := Δ) (x := u) (Common.pos_of_one_le hh)).andE₂
  have hdv := (div_mod_at (Γ := Δ) (x := v) (Common.pos_of_one_le hh)).andE₂
  exact RationalBlockShift.commute dim hN hh
    (isBlockShiftTable_at htab hu) (isBlockShiftTable_at htab hv)
    (commutes_entry_symm commF hdu hdv)
    (commutes_entry_inRegAlg commF hB hdu)
    (commutes_entry_inRegAlg commF hB hdv)

/-- Every degree-`N` block-shift table over a commutative base algebra with regular
wrap carry `B` forms a commutative unital rational algebra with unit `stdCol d zero`. -/
theorem blockShift_isCommRatAlg {E F B N h d : PTm n}
    (commF : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d)
    (hB : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h B) :
    Γ ⊢[PRAAx] isCommRatAlg E (stdCol d zero) d :=
  RationalCommutingBasis.algebra
    (blockShift_isAlgRightUnit commF hN hh dim htab)
    (blockShift_isAlgComm commF hN hh dim htab hB)

/-- Every standard basis vector `stdCol d j` (`j < d`) is integral. -/
theorem integer_stdCol (d j : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] integerRect (stdCol d j) d one :=
  RationalLatticeBox.integer_column (integer_identity d) hj

/-- Every block inclusion `block N h s` (`s < N`, `d ≐ N * h`) is integral. -/
theorem integer_block {N h d s : PTm n}
    (hs : Γ ⊢[PRAAx] lt s N) (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] integerRect (block N h s) d h :=
  eqSubstPairs_of_eq (integerRect (var 0) (var 1) (var 2))
    ![⟨block N h s, block N h s, .eqRefl _⟩, ⟨N * h, d, dim.eqSymm⟩, ⟨one * h, h, one_mul h⟩]
    (by simp only [subst_integerRect, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]; rfl)
    (by simp only [subst_integerRect, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])
    (integer_kron (integer_stdCol N s hs) (integer_identity h))

private theorem wellFormedRect_colOfMat {A d j : PTm n}
    (hA : Γ ⊢[PRAAx] RationalMatrixAlgebra.wellFormedRect A d d)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] RationalMatrixAlgebra.wellFormedRect
      (RationalStarAlgebraTraceForm.colOfMat A j d) d one := by
  unfold RationalMatrixAlgebra.wellFormedRect RationalMatrixAlgebra.wellFormedRow
  ipra_enter [hi, hc] with [hA, hj] using
    [subst_cell, RationalNormalForm.subst_wellFormed,
     RationalStarAlgebraTraceForm.subst_colOfMat,
     RationalMatrixAlgebra.subst_wellFormedRect, InductTactics.subst_one]
  ipra_scope [i, c] sh Δ
  have hc0 : Δ ⊢[PRAAx] c ≐ zero := Order.eq_zero_of_lt_one hc
  have heq := (RationalMatrixAlgebra.cell_congr (.eqRefl _) (.eqRefl i) hc0).eqTrans
    (RationalStarAlgebraTraceForm.colOfMat_at (sh A) (sh j) (sh d) i hi)
  exact RationalMatrixAlgebra.wellFormed_congr heq
    (RationalMatrixAlgebra.wellFormedRect_at hA hi hj)

private theorem integer_rect_of_matEq_local {A B r s : PTm n}
    (wf : Γ ⊢[PRAAx] RationalMatrixAlgebra.wellFormedRect A r s)
    (eq : Γ ⊢[PRAAx] matEq A B r s) (ib : Γ ⊢[PRAAx] integerRect B r s) :
    Γ ⊢[PRAAx] integerRect A r s := by
  apply RationalIntegralBlocks.integer_of_rectTests
  ipra_enter [_bound, hp] with [wf, eq, ib] using
    [RationalIntegralBlocks.rectTests, AnalyticNumberTheory.Fermat.subst_prime,
     RationalMatrixAlgebra.subst_integralRect, RationalMatrixAlgebra.subst_wellFormedRect,
     subst_matEq, subst_integerRect]
  exact RationalMatrixAlgebra.integralRect_congr_matEq _ _ _ _ _ hp wf eq
    (RationalIntegralBlocks.integral_of_integer hp ib)

/-- Every basis matrix `entry E k` of a well-formed block-shift table over an
integral base order with integral wrap carry `B` is integral. -/
theorem blockShift_integerBasis {E F B N h d : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d)
    (iF : Γ ⊢[PRAAx] integerBasis F h)
    (iB : Γ ⊢[PRAAx] integerRect B h h)
    (wf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      RationalMatrixAlgebra.wellFormedRect
        (entry (Syn.shift E) (var 0)) (Syn.shift d) (Syn.shift d))) :
    Γ ⊢[PRAAx] integerBasis E d := by
  unfold integerBasis
  ipra_enter [hk] with [hN, hh, dim, htab, iF, iB, wf] using
    [subst_integerRect, subst_entry, subst_isBlockShiftTable, subst_integerBasis,
     RationalMatrixAlgebra.subst_wellFormedRect]
  ipra_scope k sh Δ
  let E' := sh E
  let F' := sh F
  let B' := sh B
  let N' := sh N
  let h' := sh h
  let d' := sh d
  have hwf_k : Δ ⊢[PRAAx] RationalMatrixAlgebra.wellFormedRect (entry E' k) d' d' := by
    have h1 := wf.allE k
    simp only [Fm.subst_imp, subst_lt, RationalMatrixAlgebra.subst_wellFormedRect, subst_entry,
      Syn.subst_var, Syn.inst_zero, InductTactics.subst_up_shift_raw,
      InductTactics.subst_inst_shift_raw] at h1
    exact h1.impE hk
  have hdm_k := (div_mod_at (Γ := Δ) (x := k) (Common.pos_of_one_le hh)).andE₂
  have iFk : Δ ⊢[PRAAx] integerRect (entry F' (rem k h')) h' h' :=
    RationalIntegralBlocks.integerBasis_at iF hdm_k
  have hstep_k := isBlockShiftTable_at htab hk
  unfold RationalDeterminantPrimeIntegral.integerMatrix RationalDeterminantPrimeIntegral.integerRow
  ipra_enter [hi, hj] with [hN, hh, dim, hstep_k, iFk, iB, hwf_k] using
    [subst_integerRect, RationalSupMetric.subst_denominatorOf, subst_cell,
     subst_entry, subst_shifts, subst_factor, subst_block, subst_stdCol, subst_power,
     RationalMatrixAlgebra.subst_wellFormedRect, quo, rem, InductTactics.subst_one]
  ipra_scope [i, j] sh2 Δ2
  have hdm_j := div_mod_at (Γ := Δ2) (x := j) (Common.pos_of_one_le hh)
  have hu := kron_quo_lt (lt_congr (.eqRefl j) dim hj)
  have hstd := RationalBlockShift.standard (Γ := Δ2) dim hh hj
  have hst := step_at hstep_k hu
  have hcol_eq : Δ2 ⊢[PRAAx] matEq
      (RationalStarAlgebraTraceForm.colOfMat (entry (sh2 E') (sh2 k)) j (sh2 d'))
      (matMul (matMul (block (sh2 N') (sh2 h') (rem (quo (sh2 k) (sh2 h') + quo j (sh2 h')) (sh2 N')))
        (factor (sh2 B') (entry (sh2 F') (rem (sh2 k) (sh2 h'))) (sh2 h')
          (quo (quo (sh2 k) (sh2 h') + quo j (sh2 h')) (sh2 N')))
        (sh2 d') (sh2 h') (sh2 h')) (stdCol (sh2 h') (rem j (sh2 h'))) (sh2 d') (sh2 h') one)
      (sh2 d') one :=
    ipra_chain matEq_trans [
      matEq_symm (matMul_stdCol (entry (sh2 E') (sh2 k)) (sh2 d') (sh2 d') j hj),
      matMul_congr_right (entry (sh2 E') (sh2 k)) (sh2 d') (sh2 d') one (matEq_symm hstd),
      matEq_symm (matMul_assoc (entry (sh2 E') (sh2 k))
        (block (sh2 N') (sh2 h') (quo j (sh2 h')))
        (stdCol (sh2 h') (rem j (sh2 h'))) (sh2 d') (sh2 d') (sh2 h') one),
      matMul_congr_left (stdCol (sh2 h') (rem j (sh2 h'))) (sh2 d') (sh2 h') one hst]
  have hrhs_int : Δ2 ⊢[PRAAx] integerRect
      (matMul (matMul (block (sh2 N') (sh2 h') (rem (quo (sh2 k) (sh2 h') + quo j (sh2 h')) (sh2 N')))
        (factor (sh2 B') (entry (sh2 F') (rem (sh2 k) (sh2 h'))) (sh2 h')
          (quo (quo (sh2 k) (sh2 h') + quo j (sh2 h')) (sh2 N')))
        (sh2 d') (sh2 h') (sh2 h')) (stdCol (sh2 h') (rem j (sh2 h'))) (sh2 d') (sh2 h') one)
      (sh2 d') one :=
    integer_mul
      (integer_mul
        (integer_block (div_mod_at (Common.pos_of_one_le hN)).andE₂ dim)
        (integer_mul (integer_power _ iB) iFk))
      (integer_stdCol (sh2 h') (rem j (sh2 h')) hdm_j.andE₂)
  have hwf_col := wellFormedRect_colOfMat hwf_k hj
  have hcol_int := integer_rect_of_matEq_local hwf_col hcol_eq hrhs_int
  have hden := integer_at hcol_int hi (le_refl one)
  have hcell_eq := RationalStarAlgebraTraceForm.colOfMat_at (entry (sh2 E') (sh2 k)) j (sh2 d') i hi
  exact (RewriteTactics.eqCongrPairs_of_eq
    (lhs := RationalSupMetric.denominatorOf (cell (entry (sh2 E') (sh2 k)) i j))
    (rhs := RationalSupMetric.denominatorOf
      (cell (RationalStarAlgebraTraceForm.colOfMat (entry (sh2 E') (sh2 k)) j (sh2 d')) i zero))
    (RationalSupMetric.denominatorOf (var 0))
    ![⟨_, _, hcell_eq.eqSymm⟩]
    (by simp only [RationalSupMetric.subst_denominatorOf, Syn.subst_var, Matrix.cons_val_zero])
    (by simp only [RationalSupMetric.subst_denominatorOf, Syn.subst_var, Matrix.cons_val_zero])).eqTrans hden

end BlockShiftAlgebra

-- ============================================================================
-- Section 2: Rectangular ambient-root embedding and field / orderData tests
-- ============================================================================

section AmbientRadicalEmbedding

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Summand `(s, (W, (J₀, (N, (h, (r, d)))))) ↦ (W^s · J₀) · rowBlock N h s`. -/
def radicalEmbedSummand : PTm 2 :=
  let s := var 0
  let p := var 1
  let W := fstT p
  let J₀ := fstT (sndT p)
  let N := fstT (sndT (sndT p))
  let h := fstT (sndT (sndT (sndT p)))
  let r := fstT (sndT (sndT (sndT (sndT p))))
  let d := sndT (sndT (sndT (sndT (sndT p))))
  matMul (matMul (power W r s) J₀ r r h) (rowBlock N h s) r h d

/-- Rectangular `r × d` block-Krylov embedding `∑_{s < N} (W^s · J₀) · rowBlock N h s`. -/
def radicalAmbientEmbed (W J₀ N h r d : PTm n) : PTm n :=
  rectMatSum radicalEmbedSummand N (pairT W (pairT J₀ (pairT N (pairT h (pairT r d))))) r d

ipra_subst radicalAmbientEmbed [subst_rectMatSum, subst_pairT]

private theorem inst2_radicalEmbedSummand (W J₀ N h r d s : PTm n) :
    Γ ⊢[PRAAx] inst2 radicalEmbedSummand s
        (pairT W (pairT J₀ (pairT N (pairT h (pairT r d))))) ≐
      matMul (matMul (power W r s) J₀ r r h) (rowBlock N h s) r h d := by
  change Γ ⊢[PRAAx] Syn.subst ![s, pairT W (pairT J₀ (pairT N (pairT h (pairT r d))))]
    radicalEmbedSummand ≐ _
  simp only [radicalEmbedSummand, subst_matMul, subst_power, subst_rowBlock, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_pair_simp using [subst_matMul, subst_power, subst_rowBlock]

attribute [irreducible] radicalEmbedSummand

private theorem embedSummand_block_eq {W J₀ N h r d u : PTm n}
    (hu : Γ ⊢[PRAAx] lt u N) (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] matEq
      (matMul (inst2 radicalEmbedSummand u (pairT W (pairT J₀ (pairT N (pairT h (pairT r d))))))
        (block N h u) r d h)
      (matMul (power W r u) J₀ r r h) r h :=
  ipra_chain matEq_trans [
    matMul_congr_left (block N h u) r d h (matEq_of_eq (inst2_radicalEmbedSummand W J₀ N h r d u)),
    matMul_assoc (matMul (power W r u) J₀ r r h) (rowBlock N h u) (block N h u) r h d h,
    matMul_congr_right (matMul (power W r u) J₀ r r h) r h h (rowBlock_block_eq hu dim),
    matMul_id_right (matMul (power W r u) J₀ r r h) r h]

private theorem embedSummand_block_ne {W J₀ N h r d s u : PTm n}
    (hs : Γ ⊢[PRAAx] lt s N) (hu : Γ ⊢[PRAAx] lt u N) (hne : Γ ⊢[PRAAx] neg (s ≐ u))
    (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] matEq
      (matMul (inst2 radicalEmbedSummand s (pairT W (pairT J₀ (pairT N (pairT h (pairT r d))))))
        (block N h u) r d h)
      (zeroMat r h) r h :=
  ipra_chain matEq_trans [
    matMul_congr_left (block N h u) r d h (matEq_of_eq (inst2_radicalEmbedSummand W J₀ N h r d s)),
    matMul_assoc (matMul (power W r s) J₀ r r h) (rowBlock N h s) (block N h u) r h d h,
    matMul_congr_right (matMul (power W r s) J₀ r r h) r h h (rowBlock_block_ne hs hu hne dim),
    matMul_zero_right r h h (matMul (power W r s) J₀ r r h)]

private theorem radicalAmbientEmbed_partial {W J₀ N h r d u : PTm n} (k : PTm n)
    (hu : Γ ⊢[PRAAx] lt u N) (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    let p := pairT W (pairT J₀ (pairT N (pairT h (pairT r d))))
    Γ ⊢[PRAAx] le k N ⟶
      ((le k u ⟶ matEq (matMul (rectMatSum radicalEmbedSummand k p r d) (block N h u) r d h)
          (zeroMat r h) r h) ⋏
       (lt u k ⟶ matEq (matMul (rectMatSum radicalEmbedSummand k p r d) (block N h u) r d h)
          (matMul (power W r u) J₀ r r h) r h)) := by
  dsimp only
  ipra_binduct k using [subst_matEq, subst_matMul, subst_rectMatSum, subst_block,
    subst_zeroMat, subst_power, subst_pairT]
  · ipra_enter [_h0]
    refine .andI (.impI ?_) (.impI (lt_zero_absurd _ Prf.hyp0))
    exact matEq_trans
      (matMul_congr_left (block N h u) r d h
        (matEq_of_eq (rectMatSum_zero radicalEmbedSummand _ r d)))
      (matMul_zero_left r d h (block N h u))
  · ipra_step [ih] with [hu, dim] using [subst_matEq, subst_matMul, subst_rectMatSum, subst_block,
      subst_zeroMat, subst_power, subst_pairT]
    ipra_enter [hsk] with [ih, hu, dim] using [subst_matEq, subst_matMul, subst_rectMatSum, subst_block,
      subst_zeroMat, subst_power, subst_pairT]
    ipra_scope j sh Δ
    let W' := sh W
    let J₀' := sh J₀
    let N' := sh N
    let h' := sh h
    let r' := sh r
    let d' := sh d
    let u' := sh u
    let p' := pairT W' (pairT J₀' (pairT N' (pairT h' (pairT r' d'))))
    let Bu := block N' h' u'
    have hk : Δ ⊢[PRAAx] lt j N' := hsk
    have hih := ih.impE (le_of_lt hk)
    have hstep := rectMatSum_mul_succ_r (Γ := Δ) radicalEmbedSummand j p' r' d' Bu h'
    refine .andI ?_ ?_
    · ipra_enter [hsu]
      have hlt : _ ⊢[PRAAx] lt j u' := lt_of_lt_of_le (le_refl (succ j)) hsu
      have hne : _ ⊢[PRAAx] neg (j ≐ u') := Common.ne_of_lt hlt
      exact ipra_chain matEq_trans [
        hstep.wk,
        matAdd_congr_matEq
          (hih.wk.andE₁.impE (le_of_lt hlt))
          (embedSummand_block_ne hk.wk hu.wk hne dim.wk),
        matAdd_zero_right _ r' h']
    · ipra_enter [hult]
      have hstep1 := hstep.wk (ψ := lt u' (succ j))
      have hih1 := hih.wk (ψ := lt u' (succ j))
      have hk1 := hk.wk (ψ := lt u' (succ j))
      have hu1 := hu.wk (ψ := lt u' (succ j))
      have dim1 := dim.wk (ψ := lt u' (succ j))
      ipra_cases lt_succ_cases hult as [hlt, heq] with [hih1, hk1, hu1, dim1, hstep1]
      · have hne : _ ⊢[PRAAx] neg (j ≐ u') := Order.ne_symm (Common.ne_of_lt hlt)
        exact ipra_chain matEq_trans [
          hstep1,
          matAdd_congr_matEq (hih1.andE₂.impE hlt) (embedSummand_block_ne hk1 hu1 hne dim1),
          matAdd_zero_right _ r' h']
      · have hle : _ ⊢[PRAAx] le j u' := le_congr (.eqRefl j) heq.eqSymm (le_refl j)
        have hinst := matEq_of_eq (M := r') (N := d') (inst2_congr_first_r radicalEmbedSummand p' heq.eqSymm)
        exact ipra_chain matEq_trans [
          hstep1,
          matAdd_congr_matEq (hih1.andE₁.impE hle)
            (matEq_trans (matMul_congr_left Bu r' d' h' hinst) (embedSummand_block_eq hu1 dim1)),
          matAdd_zero_left _ r' h']

/-- Evaluating `radicalAmbientEmbed W J₀ N h r d` on block `u` (`u < N`) yields `W^u · J₀`. -/
theorem radicalAmbientEmbed_block {W J₀ N h r d u : PTm n}
    (hu : Γ ⊢[PRAAx] lt u N) (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] matEq (matMul (radicalAmbientEmbed W J₀ N h r d) (block N h u) r d h)
      (matMul (power W r u) J₀ r r h) r h :=
  ((radicalAmbientEmbed_partial (W := W) (J₀ := J₀) (N := N) (h := h) (r := r) (d := d)
    (u := u) N hu dim).impE (le_refl N)).andE₂.impE hu

/-- `radicalAmbientEmbed` preserves the first basis vector `stdCol d zero ↦ J₀ · stdCol h zero`. -/
theorem radicalAmbientEmbed_unit {W J₀ N h r d : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] matEq (matMul (radicalAmbientEmbed W J₀ N h r d) (stdCol d zero) r d one)
      (matMul J₀ (stdCol h zero) r h one) r one := by
  have hunit := inclusion_stdCol_zero hN hh dim
  have hb := radicalAmbientEmbed_block (W := W) (J₀ := J₀) (N := N) (h := h) (r := r) (d := d)
    (u := zero) hN dim
  exact ipra_chain matEq_trans [
    matMul_congr_right (radicalAmbientEmbed W J₀ N h r d) r d one (matEq_symm hunit),
    matEq_symm (matMul_assoc (radicalAmbientEmbed W J₀ N h r d) (block N h zero)
      (stdCol h zero) r d h one),
    matMul_congr_left (stdCol h zero) r h one hb,
    matMul_congr_left (stdCol h zero) r h one
      (matEq_trans (matMul_congr_left J₀ r r h (matEq_of_eq (M := r) (N := r) (power_zero W r))) (matMul_id_left J₀ r h))]

attribute [irreducible] radicalAmbientEmbed

private def basisTransport (E Ω J d r : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    transportAt (Syn.shift E) (Syn.shift Ω) (Syn.shift J) (Syn.shift J)
      (Syn.shift d) (Syn.shift r) (stdCol (Syn.shift d) (var 0)))

ipra_subst basisTransport
  [subst_transportAt, subst_stdCol, Syn.subst_shift, Syn.shift_subst]

private theorem basisTransport_at {E Ω J d r j : PTm n}
    (hbt : Γ ⊢[PRAAx] basisTransport E Ω J d r) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] transportAt E Ω J J d r (stdCol d j) := by
  ipra_elim hbt at j with [hj] using [basisTransport, subst_transportAt, subst_stdCol]

private theorem transportAt_of_basisTransport {E e Ω aΩ J d r : PTm n}
    (src : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (dst : Γ ⊢[PRAAx] isCommRatAlg Ω aΩ r)
    (hbt : Γ ⊢[PRAAx] basisTransport E Ω J d r)
    (x : PTm n) :
    Γ ⊢[PRAAx] transportAt E Ω J J d r x := by
  unfold transportAt
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hi] with [src, dst, hbt] using
    [subst_matEq, subst_matMul, subst_regRep, subst_stdCol,
     subst_isCommRatAlg, subst_basisTransport, InductTactics.subst_one]
  ipra_scope i sh Δ
  let E' := sh E; let Ω' := sh Ω; let J' := sh J; let d' := sh d; let r' := sh r; let x' := sh x
  let ei := stdCol d' i
  have hbi : Δ ⊢[PRAAx] matEq (matMul J' (regRep E' d' ei) r' d' d')
      (matMul (regRep Ω' r' (matMul J' ei r' d' one)) J' r' r' d') r' d' :=
    basisTransport_at hbt hi
  exact ipra_chain matEq_trans [
    matMul_assoc J' (regRep E' d' x') ei r' d' d' one,
    matMul_congr_right J' r' d' one (RationalCoupled.algMul_comm src x' ei),
    matEq_symm (matMul_assoc J' (regRep E' d' ei) x' r' d' d' one),
    matMul_congr_left x' r' d' one hbi,
    matMul_assoc (regRep Ω' r' (matMul J' ei r' d' one)) J' x' r' r' d' one,
    RationalCoupled.algMul_comm dst (matMul J' ei r' d' one) (matMul J' x' r' d' one),
    matEq_symm (matMul_assoc (regRep Ω' r' (matMul J' x' r' d' one)) J' ei r' r' d' one)]

/-- For commutative rational algebras `(E, e, d)` and `(Ω, aΩ, r)`,
`transportAt E Ω J J d r x` reduces to basis columns `stdCol d i` (`i < d`)
via `matEq_of_action` and `RationalCoupled.algMul_comm`. -/
theorem transportAt_of_basis {E e Ω aΩ J d r : PTm n}
    (src : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (dst : Γ ⊢[PRAAx] isCommRatAlg Ω aΩ r)
    (hbase : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      transportAt (Syn.shift E) (Syn.shift Ω) (Syn.shift J) (Syn.shift J)
        (Syn.shift d) (Syn.shift r) (stdCol (Syn.shift d) (var 0))))
    (x : PTm n) :
    Γ ⊢[PRAAx] transportAt E Ω J J d r x :=
  transportAt_of_basisTransport src dst hbase x

private theorem regRep_power_mul {Ω aΩ r ω y : PTm n} (t : PTm n)
    (commΩ : Γ ⊢[PRAAx] isCommRatAlg Ω aΩ r) :
    let W := regRep Ω r ω
    Γ ⊢[PRAAx] matEq
      (regRep Ω r (matMul (power W r t) y r r one))
      (matMul (power W r t) (regRep Ω r y) r r r) r r := by
  dsimp only
  ipra_binduct t using [subst_matEq, subst_regRep, subst_matMul, subst_power, InductTactics.subst_one]
  · exact ipra_chain matEq_trans [
      regRep_congr_matEq (matEq_trans
        (matMul_congr_left y r r one (matEq_of_eq (M := r) (N := r) (power_zero (regRep Ω r ω) r)))
        (matMul_id_left y r one)),
      matEq_symm (matMul_id_left (regRep Ω r y) r r),
      matMul_congr_left (regRep Ω r y) r r r
        (matEq_symm (matEq_of_eq (M := r) (N := r) (power_zero (regRep Ω r ω) r)))]
  · ipra_step [ih] with [commΩ] using
      [subst_matEq, subst_regRep, subst_matMul, subst_power, subst_isCommRatAlg, InductTactics.subst_one]
    ipra_scope m sh Δ
    let Ω' := sh Ω; let aΩ' := sh aΩ; let r' := sh r; let ω' := sh ω; let y' := sh y
    let W' := regRep Ω' r' ω'
    let pm := power W' r' m
    exact ipra_chain matEq_trans [
      regRep_congr_matEq (matEq_trans
        (matMul_congr_left y' r' r' one (matEq_of_eq (M := r') (N := r') (power_succ W' r' m)))
        (matMul_assoc W' pm y' r' r' r' one)),
      RationalStarAlgebraTraceForm.regRep_algMul Ω' aΩ' r' ω' (matMul pm y' r' r' one) commΩ.andE₁,
      matMul_congr_right W' r' r' r' ih,
      matEq_symm (matMul_assoc W' pm (regRep Ω' r' y') r' r' r' r'),
      matMul_congr_left (regRep Ω' r' y') r' r' r' (matEq_symm (matEq_of_eq (M := r') (N := r') (power_succ W' r' m)))]

private def baseIntertwines (J₀ F Ω r h : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift h) (Syn.shift h))
      (matMul (regRep (Syn.shift Ω) (Syn.shift r)
        (matMul (Syn.shift J₀) (stdCol (Syn.shift h) (var 0)) (Syn.shift r) (Syn.shift h) one))
        (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
      (Syn.shift r) (Syn.shift h))

ipra_subst baseIntertwines
  [subst_matEq, subst_matMul, subst_entry, subst_regRep, subst_stdCol,
   InductTactics.subst_one, Syn.subst_shift, Syn.shift_subst]

private theorem baseIntertwines_at {J₀ F Ω r h j : PTm n}
    (hbi : Γ ⊢[PRAAx] baseIntertwines J₀ F Ω r h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (matMul J₀ (entry F j) r h h)
      (matMul (regRep Ω r (matMul J₀ (stdCol h j) r h one)) J₀ r r h) r h := by
  ipra_elim hbi at j with [hj] using
    [baseIntertwines, subst_matEq, subst_matMul, subst_entry, subst_regRep, subst_stdCol,
     InductTactics.subst_one]

private theorem radicalAmbientEmbed_stdCol_at (W J₀ r : PTm n) {N h d k : PTm n}
    (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] matEq
      (matMul (radicalAmbientEmbed W J₀ N h r d) (stdCol d k) r d one)
      (matMul (power W r (quo k h)) (matMul J₀ (stdCol h (rem k h)) r h one) r r one)
      r one := by
  let J := radicalAmbientEmbed W J₀ N h r d
  let s := quo k h
  let j := rem k h
  have hdm := div_mod_at (Γ := Γ) (x := k) (Common.pos_of_one_le hh)
  have hj : Γ ⊢[PRAAx] lt j h := hdm.andE₂
  have hs : Γ ⊢[PRAAx] lt s N := kron_quo_lt (lt_congr (.eqRefl k) dim hk)
  have hback : Γ ⊢[PRAAx] s * h + j ≐ k :=
    (congrAdd (mul_comm s h) (.eqRefl j)).eqTrans hdm.andE₁.eqSymm
  have hbs := block_standard (Γ := Γ) hs dim hj
  exact ipra_chain matEq_trans [
    matMul_congr_right J r d one (matEq_of_eq (M := d) (N := one) (stdCol_congr_idx d hback.eqSymm)),
    matMul_congr_right J r d one (matEq_symm hbs),
    matEq_symm (matMul_assoc (Γ := Γ) J (block N h s) (stdCol h j) r d h one),
    matMul_congr_left (stdCol h j) r h one (radicalAmbientEmbed_block (W := W) (J₀ := J₀) hs dim),
    matMul_assoc (Γ := Γ) (power W r s) J₀ (stdCol h j) r r h one]

private theorem radical_carry_eval {W J₀ B X N r h s u : PTm n}
    (hs : Γ ⊢[PRAAx] lt s N) (hu : Γ ⊢[PRAAx] lt u N)
    (hroot : Γ ⊢[PRAAx] matEq (matMul (power W r N) J₀ r r h) (matMul J₀ B r h h) r h) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (power W r (rem (s + u) N)) J₀ r r h)
        (factor B X h (quo (s + u) N)) r h h)
      (matMul (power W r (s + u)) (matMul J₀ X r h h) r r h) r h := by
  refine .orE (lt_or_le (Γ := Γ) (s + u) N) ?_ ?_
  · let Δlt := lt (s + u) N :: Γ
    have hlt : Δlt ⊢[PRAAx] lt (s + u) N := Prf.hyp0
    have hnc := Order.no_carry hlt
    have hpow := matEq_of_eq (M := r) (N := r) (power_congr_exp_r W r hnc.andE₂)
    have hfac := matEq_trans
      (matEq_of_eq (M := h) (N := h) (factor_congr_exp_r B X h hnc.andE₁))
      (factor_zero (Γ := Δlt) B X h)
    have hl1 := matMul_congr_left (factor B X h (quo (s + u) N)) r h h
      (matMul_congr_left J₀ r r h hpow)
    have hl2 := matMul_congr_right (matMul (power W r (s + u)) J₀ r r h) r h h hfac
    have hl3 := matMul_assoc (Γ := Δlt) (power W r (s + u)) J₀ X r r h h
    exact ipra_chain matEq_trans [hl1, hl2, hl3]
  · let Δge := le N (s + u) :: Γ
    have hge : Δge ⊢[PRAAx] le N (s + u) := Prf.hyp0
    have hsc := Order.single_carry hs.wk hu.wk hge
    let t := monus (s + u) N
    have hpow := matEq_of_eq (M := r) (N := r) (power_congr_exp_r W r hsc.andE₂)
    have hfac := matEq_trans
      (matEq_of_eq (M := h) (N := h) (factor_congr_exp_r B X h hsc.andE₁))
      (RationalBlockCarry.factor_one (Γ := Δge) B X h)
    have hexp : Δge ⊢[PRAAx] t + N ≐ s + u :=
      (add_comm t N).eqTrans (eq_add_of_le hge).eqSymm
    have hWtN : Δge ⊢[PRAAx] matEq
        (matMul (matMul (power W r t) J₀ r r h) B r h h)
        (matMul (power W r (s + u)) J₀ r r h) r h :=
      ipra_chain matEq_trans [
        matMul_assoc (Γ := Δge) (power W r t) J₀ B r r h h,
        matMul_congr_right (power W r t) r r h (matEq_symm hroot.wk),
        matEq_symm (matMul_assoc (Γ := Δge) (power W r t) (power W r N) J₀ r r r h),
        matMul_congr_left J₀ r r h (matEq_symm (power_add (Γ := Δge) W r t N)),
        matMul_congr_left J₀ r r h (matEq_of_eq (M := r) (N := r) (power_congr_exp_r W r hexp))]
    have hl1 := matMul_congr_left (factor B X h (quo (s + u) N)) r h h
      (matMul_congr_left J₀ r r h hpow)
    have hl2 := matMul_congr_right (matMul (power W r t) J₀ r r h) r h h hfac
    have hl3 := matEq_symm (matMul_assoc (Γ := Δge) (matMul (power W r t) J₀ r r h) B X r h h h)
    have hl4 := matMul_congr_left X r h h hWtN
    have hl5 := matMul_assoc (Γ := Δge) (power W r (s + u)) J₀ X r r h h
    exact ipra_chain matEq_trans [hl1, hl2, hl3, hl4, hl5]

private theorem radicalAmbientEmbed_transport_lhs_at {E F B N h d Ω r J₀ ω k u : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (_hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d)
    (hroot : Γ ⊢[PRAAx] matEq (matMul (power (regRep Ω r ω) r N) J₀ r r h) (matMul J₀ B r h h) r h)
    (hk : Γ ⊢[PRAAx] lt k d) (hu : Γ ⊢[PRAAx] lt u N) :
    let W := regRep Ω r ω
    let J := radicalAmbientEmbed W J₀ N h r d
    Γ ⊢[PRAAx] matEq
      (matMul (matMul J (regRep E d (stdCol d k)) r d d) (block N h u) r d h)
      (matMul (power W r (quo k h + u)) (matMul J₀ (entry F (rem k h)) r h h) r r h)
      r h := by
  intro W J
  let s := quo k h
  let j := rem k h
  have hs : Γ ⊢[PRAAx] lt s N := kron_quo_lt (lt_congr (.eqRefl k) dim hk)
  have hEk := isBlockShiftTable_at htab hk
  have hrem_lt : Γ ⊢[PRAAx] lt (rem (s + u) N) N :=
    (div_mod_at (Γ := Γ) (x := s + u) (Common.pos_of_one_le hN)).andE₂
  exact ipra_chain matEq_trans [
    matMul_congr_left (block N h u) r d h
      (matMul_congr_right J r d d (regRep_stdCol E d k hk)),
    matMul_assoc (Γ := Γ) J (entry E k) (block N h u) r d d h,
    matMul_congr_right J r d h (step_at hEk hu),
    matEq_symm (matMul_assoc (Γ := Γ) J (block N h (rem (s + u) N))
      (factor B (entry F j) h (quo (s + u) N)) r d h h),
    matMul_congr_left (factor B (entry F j) h (quo (s + u) N)) r h h
      (radicalAmbientEmbed_block (W := W) (J₀ := J₀) hrem_lt dim),
    radical_carry_eval hs hu hroot]

private theorem radicalAmbientEmbed_transport_rhs_at (ω : PTm n) {F N h d Ω aΩ r J₀ k u : PTm n}
    (commΩ : Γ ⊢[PRAAx] isCommRatAlg Ω aΩ r)
    (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (hbi : Γ ⊢[PRAAx] baseIntertwines J₀ F Ω r h)
    (hk : Γ ⊢[PRAAx] lt k d) (hu : Γ ⊢[PRAAx] lt u N) :
    let W := regRep Ω r ω
    let J := radicalAmbientEmbed W J₀ N h r d
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (regRep Ω r (matMul J (stdCol d k) r d one)) J r r d)
        (block N h u) r d h)
      (matMul (power W r (quo k h + u)) (matMul J₀ (entry F (rem k h)) r h h) r r h)
      r h := by
  intro W J
  let s := quo k h
  let j := rem k h
  let y₀ := matMul J₀ (stdCol h j) r h one
  let R₀ := regRep Ω r y₀
  let RJ := regRep Ω r (matMul J (stdCol d k) r d one)
  let Psu := matMul (power W r u) J₀ r r h
  have hj : Γ ⊢[PRAAx] lt j h :=
    (div_mod_at (Γ := Γ) (x := k) (Common.pos_of_one_le hh)).andE₂
  have hbase_j := baseIntertwines_at hbi hj
  have hJstd := radicalAmbientEmbed_stdCol_at W J₀ r hh dim hk
  have hWj_reg := regRep_power_mul (Ω := Ω) (aΩ := aΩ) (r := r) (ω := ω) (y := y₀) s commΩ
  have hR_comm : Γ ⊢[PRAAx] commutes R₀ W r := regRep_comm Ω aΩ r y₀ ω commΩ
  have hs1 := matMul_assoc (Γ := Γ) RJ J (block N h u) r r d h
  have hs2 := matMul_congr_right RJ r r h (radicalAmbientEmbed_block (W := W) (J₀ := J₀) hu dim)
  have hs3 := matMul_congr_left Psu r r h (matEq_trans (regRep_congr_matEq (E := Ω) hJstd) hWj_reg)
  have hs4 := matMul_assoc (Γ := Γ) (power W r s) R₀ Psu r r r h
  have hs5 := matMul_congr_right (power W r s) r r h
    (matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) R₀ (power W r u) J₀ r r r h))
      (matEq_trans (matMul_congr_left J₀ r r h (commute_power u hR_comm))
        (matMul_assoc (Γ := Γ) (power W r u) R₀ J₀ r r r h)))
  have hs6 := matEq_symm (matMul_assoc (Γ := Γ) (power W r s) (power W r u)
    (matMul R₀ J₀ r r h) r r r h)
  have hs7 := matMul_congr_left (matMul R₀ J₀ r r h) r r h
    (matEq_symm (power_add (Γ := Γ) W r s u))
  have hs8 := matMul_congr_right (power W r (s + u)) r r h (matEq_symm hbase_j)
  exact ipra_chain matEq_trans [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]

private theorem radicalAmbientEmbed_transport_col_at {E F B N h d Ω aΩ r J₀ ω k u : PTm n}
    (commΩ : Γ ⊢[PRAAx] isCommRatAlg Ω aΩ r)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d)
    (hbi : Γ ⊢[PRAAx] baseIntertwines J₀ F Ω r h)
    (hroot : Γ ⊢[PRAAx] matEq (matMul (power (regRep Ω r ω) r N) J₀ r r h) (matMul J₀ B r h h) r h)
    (hk : Γ ⊢[PRAAx] lt k d) (hu : Γ ⊢[PRAAx] lt u N) :
    let W := regRep Ω r ω
    let J := radicalAmbientEmbed W J₀ N h r d
    Γ ⊢[PRAAx] matEq
      (matMul (matMul J (regRep E d (stdCol d k)) r d d) (block N h u) r d h)
      (matMul (matMul (regRep Ω r (matMul J (stdCol d k) r d one)) J r r d) (block N h u) r d h)
      r h :=
  matEq_trans
    (radicalAmbientEmbed_transport_lhs_at hN hh dim htab hroot hk hu)
    (matEq_symm (radicalAmbientEmbed_transport_rhs_at ω commΩ hh dim hbi hk hu))

/-- Key basis intertwining identity for `radicalAmbientEmbed`: if `J₀` intertwines
every base matrix `entry F j` with `Ω` and `W = regRep Ω r ω` satisfies
`W^N J₀ ≈ J₀ B`, then `J = radicalAmbientEmbed W J₀ N h r d` intertwines every
basis matrix `entry E k` (`k < d`) with `Ω`. -/
theorem radicalAmbientEmbed_transport_basis {E F B N h d Ω aΩ r J₀ ω : PTm n}
    (commΩ : Γ ⊢[PRAAx] isCommRatAlg Ω aΩ r)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d)
    (hbase : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift h) (Syn.shift h))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift h) (var 0)) (Syn.shift r) (Syn.shift h) one))
          (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
        (Syn.shift r) (Syn.shift h)))
    (hroot : Γ ⊢[PRAAx] matEq
      (matMul (power (regRep Ω r ω) r N) J₀ r r h)
      (matMul J₀ B r h h) r h) :
    let W := regRep Ω r ω
    let J := radicalAmbientEmbed W J₀ N h r d
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      transportAt (Syn.shift E) (Syn.shift Ω) (Syn.shift J) (Syn.shift J)
        (Syn.shift d) (Syn.shift r) (stdCol (Syn.shift d) (var 0))) := by
  intro W J
  have hbi : Γ ⊢[PRAAx] baseIntertwines J₀ F Ω r h := hbase
  refine .allI (.impI ?_)
  have hcΩ₁ := commΩ.shift; unfold Fm.shift at hcΩ₁; rw [subst_isCommRatAlg] at hcΩ₁
  have hN₁ := hN.shift; unfold Fm.shift at hN₁; rw [subst_le, InductTactics.subst_one] at hN₁
  have hh₁ := hh.shift; unfold Fm.shift at hh₁; rw [subst_le, InductTactics.subst_one] at hh₁
  have hdim₁ := dim.shift; unfold Fm.shift at hdim₁; rw [Fm.subst_eq, PTm.subst_mul] at hdim₁
  have htab₁ := htab.shift; unfold Fm.shift at htab₁; rw [subst_isBlockShiftTable] at htab₁
  have hbi₁ := hbi.shift; unfold Fm.shift at hbi₁; rw [subst_baseIntertwines] at hbi₁
  have hroot₁ := hroot.shift; unfold Fm.shift at hroot₁
  rw [subst_matEq, subst_matMul, subst_power, subst_regRep, subst_matMul] at hroot₁
  have hcΩ₁' := hcΩ₁.wk (ψ := lt (var 0) (Syn.shift d))
  have hN₁' := hN₁.wk (ψ := lt (var 0) (Syn.shift d))
  have hh₁' := hh₁.wk (ψ := lt (var 0) (Syn.shift d))
  have hdim₁' := hdim₁.wk (ψ := lt (var 0) (Syn.shift d))
  have htab₁' := htab₁.wk (ψ := lt (var 0) (Syn.shift d))
  have hbi₁' := hbi₁.wk (ψ := lt (var 0) (Syn.shift d))
  have hroot₁' := hroot₁.wk (ψ := lt (var 0) (Syn.shift d))
  have hk₁ : (lt (var 0) (Syn.shift d) :: List.map Fm.shift Γ) ⊢[PRAAx]
      lt (var 0) (Syn.shift d) := Prf.hyp0
  unfold transportAt
  unfold Syn.shift
  rw [subst_radicalAmbientEmbed, subst_regRep]
  apply matEq_of_blockColEq hh₁' hdim₁'
  unfold blockColEq
  refine .allI (.impI ?_)
  have hcΩ₂ := hcΩ₁'.shift; unfold Fm.shift at hcΩ₂; rw [subst_isCommRatAlg] at hcΩ₂
  have hN₂ := hN₁'.shift; unfold Fm.shift at hN₂; rw [subst_le, InductTactics.subst_one] at hN₂
  have hh₂ := hh₁'.shift; unfold Fm.shift at hh₂; rw [subst_le, InductTactics.subst_one] at hh₂
  have hdim₂ := hdim₁'.shift; unfold Fm.shift at hdim₂; rw [Fm.subst_eq, PTm.subst_mul] at hdim₂
  have htab₂ := htab₁'.shift; unfold Fm.shift at htab₂; rw [subst_isBlockShiftTable] at htab₂
  have hbi₂ := hbi₁'.shift; unfold Fm.shift at hbi₂; rw [subst_baseIntertwines] at hbi₂
  have hroot₂ := hroot₁'.shift; unfold Fm.shift at hroot₂
  rw [subst_matEq, subst_matMul, subst_power, subst_regRep, subst_matMul] at hroot₂
  have hk₂ := hk₁.shift; unfold Fm.shift at hk₂; rw [subst_lt, Syn.subst_var] at hk₂
  simp only [Syn.shift, subst_matMul, subst_regRep, subst_radicalAmbientEmbed, subst_stdCol,
    Syn.subst_var, InductTactics.subst_one]
  exact radicalAmbientEmbed_transport_col_at
    hcΩ₂.wk hN₂.wk hh₂.wk hdim₂.wk htab₂.wk hbi₂.wk hroot₂.wk hk₂.wk Prf.hyp0

/-- Full universally quantified `transportAt` identity for `radicalAmbientEmbed`. -/
theorem radicalAmbientEmbed_transportAt {E e F B N h d Ω aΩ r J₀ ω : PTm n}
    (commE : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (commΩ : Γ ⊢[PRAAx] isCommRatAlg Ω aΩ r)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d)
    (hbase : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift h) (Syn.shift h))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift h) (var 0)) (Syn.shift r) (Syn.shift h) one))
          (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
        (Syn.shift r) (Syn.shift h)))
    (hroot : Γ ⊢[PRAAx] matEq
      (matMul (power (regRep Ω r ω) r N) J₀ r r h)
      (matMul J₀ B r h h) r h) :
    let W := regRep Ω r ω
    let J := radicalAmbientEmbed W J₀ N h r d
    Γ ⊢[PRAAx] Fm.all (transportAt (Syn.shift E) (Syn.shift Ω) (Syn.shift J) (Syn.shift J)
      (Syn.shift d) (Syn.shift r) (var 0)) := by
  intro W J
  have hbt : Γ ⊢[PRAAx] basisTransport E Ω J d r :=
    radicalAmbientEmbed_transport_basis commΩ hN hh dim htab hbase hroot
  refine .allI ?_
  have hce := commE.shift
  unfold Fm.shift at hce
  rw [subst_isCommRatAlg] at hce
  have hcΩ := commΩ.shift
  unfold Fm.shift at hcΩ
  rw [subst_isCommRatAlg] at hcΩ
  have hbt' := hbt.shift
  unfold Fm.shift at hbt'
  rw [subst_basisTransport] at hbt'
  exact transportAt_of_basisTransport hce hcΩ hbt' (var 0)

/-- Ambient-field criterion for a block-shift radical table given a left inverse `L · J ≈ I_d`. -/
theorem blockShift_isRatField_of_ambient_retraction {E F B N h d Ω aΩ r J₀ ω L : PTm n}
    (commF : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (fldΩ : Γ ⊢[PRAAx] isRatField Ω aΩ r)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d)
    (hB : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h B)
    (hbase : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift h) (Syn.shift h))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift h) (var 0)) (Syn.shift r) (Syn.shift h) one))
          (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
        (Syn.shift r) (Syn.shift h)))
    (hroot : Γ ⊢[PRAAx] matEq
      (matMul (power (regRep Ω r ω) r N) J₀ r r h)
      (matMul J₀ B r h h) r h)
    (left : Γ ⊢[PRAAx] matEq
      (matMul L (radicalAmbientEmbed (regRep Ω r ω) J₀ N h r d) d r d)
      (identityMat d) d d) :
    Γ ⊢[PRAAx] isRatField E (stdCol d zero) d :=
  have commE := blockShift_isCommRatAlg commF hN hh dim htab hB
  field_of_transport commE fldΩ left
    (radicalAmbientEmbed_transportAt commE fldΩ.andE₁ hN hh dim htab hbase hroot)

/-- Ambient-field criterion for a block-shift radical table from injectivity of
`radicalAmbientEmbed (regRep Ω r ω) J₀ N h r d` via `RationalInnerInverse.left_inverse_of_injective`. -/
theorem blockShift_isRatField_of_ambient_injective {E F B N h d Ω aΩ r J₀ ω : PTm n}
    (commF : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (fldΩ : Γ ⊢[PRAAx] isRatField Ω aΩ r)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d)
    (hB : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h B)
    (hbase : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift h) (Syn.shift h))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift h) (var 0)) (Syn.shift r) (Syn.shift h) one))
          (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
        (Syn.shift r) (Syn.shift h)))
    (hroot : Γ ⊢[PRAAx] matEq
      (matMul (power (regRep Ω r ω) r N) J₀ r r h)
      (matMul J₀ B r h h) r h)
    (inj : ∀ X : PTm n,
      Γ ⊢[PRAAx] matEq (matMul (radicalAmbientEmbed (regRep Ω r ω) J₀ N h r d) X r d one)
        (zeroMat r one) r one ⟶ vecZero X d) :
    Γ ⊢[PRAAx] isRatField E (stdCol d zero) d :=
  blockShift_isRatField_of_ambient_retraction commF fldΩ hN hh dim htab hB hbase hroot
    (RationalInnerInverse.left_inverse_of_injective inj)

/-- Full `orderData E (stdCol d zero) d (basisBound E d)` for a well-formed,
integral block-shift radical table embedded injectively into an ambient rational field `Ω`. -/
theorem blockShift_orderData_of_ambient_injective {E F B N h d Ω aΩ r J₀ ω : PTm n}
    (commF : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (fldΩ : Γ ⊢[PRAAx] isRatField Ω aΩ r)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d)
    (hB : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h B)
    (iF : Γ ⊢[PRAAx] integerBasis F h)
    (iB : Γ ⊢[PRAAx] integerRect B h h)
    (wf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      RationalMatrixAlgebra.wellFormedRect
        (entry (Syn.shift E) (var 0)) (Syn.shift d) (Syn.shift d)))
    (hbase : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift h) (Syn.shift h))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift h) (var 0)) (Syn.shift r) (Syn.shift h) one))
          (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
        (Syn.shift r) (Syn.shift h)))
    (hroot : Γ ⊢[PRAAx] matEq
      (matMul (power (regRep Ω r ω) r N) J₀ r r h)
      (matMul J₀ B r h h) r h)
    (inj : ∀ X : PTm n,
      Γ ⊢[PRAAx] matEq (matMul (radicalAmbientEmbed (regRep Ω r ω) J₀ N h r d) X r d one)
        (zeroMat r one) r one ⟶ vecZero X d) :
    Γ ⊢[PRAAx] orderData E (stdCol d zero) d (basisBound E d) :=
  have hd : Γ ⊢[PRAAx] le one d :=
    le_congr (.eqRefl one) dim.eqSymm (Common.one_le_mul N h hN hh)
  ipra_and [
    blockShift_isRatField_of_ambient_injective commF fldΩ hN hh dim htab hB hbase hroot inj,
    blockShift_integerBasis hN hh dim htab iF iB wf,
    integer_stdCol d zero hd,
    basis_bound E d,
    hd]

end AmbientRadicalEmbedding

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge


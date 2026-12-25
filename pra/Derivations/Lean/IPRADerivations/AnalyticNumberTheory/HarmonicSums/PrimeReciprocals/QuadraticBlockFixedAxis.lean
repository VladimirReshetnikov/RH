import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockShift
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockShiftCommutation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicFirstBlock
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBasisAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockIdentity
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicContractionSelectedProjection
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderBaseIndex

/-! # Fixed-axis cyclic inclusion and class-quotient bounds for degree-2 block-shift orders

Constructs the block-diagonal sign involution `S = diag(I_h, -I_h)` on any commutative
order `p` whose multiplication table acts as a degree-2 block shift over a commutative
base order `q` (`p.d ≐ two * q.d`), with arbitrary wrap carry `B`:
1. `quadraticSignMat`, `quadraticBlockInvolution`, and `quadraticBlockInvolution_*`
   identities (integrality, blocks 0 and 1, unit fixing, period 2, fixed axis).
2. `isQuadraticBlockTable` and `isQuadraticBlockTable_at`.
3. `quadraticBlock_firstBlock_regular` (direct `algMul_comm` proof, zero induction on `Y`).
4. `quadraticBlock_respects_involution` (four-case parity proof on `(s, u) ∈ {0, 1}²`).
5. Public `OrderProgram` packaging:
   - `quadraticBlock_cyclicFixedAxis`, `quadraticBlock_cyclicInclusion`
   - `quadraticBlock_maximalCyclicQuotient_card_{le,eq,eq_of_base_rows}`
   - `quadraticBlock_residueOrbit_{selectedProjection,card_le}`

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
open LeanProofs.IPRA.Analysis.RationalBlockShift (shifts subst_shifts step_at)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matAdd_congr_matEq matNeg matNeg_congr_matEq matMul_zero_right zeroMat zeroMat_at)
open LeanProofs.IPRA.Analysis.RationalCoupled (algMul_comm)
open LeanProofs.IPRA.Analysis.RationalCyclicAction (power power_zero power_succ)
open LeanProofs.IPRA.Analysis.RationalCyclicProduct (respects subst_respects)
open LeanProofs.IPRA.Analysis.RationalDivision (rationalEq_refl rationalEq_of_eq rationalEq_trans)
open LeanProofs.IPRA.Analysis.RationalFirstBlock
  (block subst_block block_standard inclusion subst_inclusion projection standard_pair)
open LeanProofs.IPRA.Analysis.RationalImageTransport (integer_scale)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerRect subst_integerRect integer_identity integer_add integer_neg integer_mul integer_kron)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalKroneckerProduct
  (matKron matMul_matKron matKron_congr_matEq matKron_id
   matKron_add_left matKron_scale_left matKron_neg_left kron_quo_lt)
open LeanProofs.IPRA.Analysis.RationalLatticeBox (stdRow subst_stdRow integer_stdRow integer_column)
open LeanProofs.IPRA.Analysis.RationalLevelBasis (cancel_scale)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat subst_identityMat matEq subst_matEq matEq_at matEq_refl matEq_symm matEq_trans
   matMul subst_matMul matMul_assoc matMul_congr_left matMul_congr_right
   matMul_id_left matMul_id_right)
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity
  (matMul_add_left matMul_neg_left matMul_neg_right matNeg_neg)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat scaleMat_one scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (matSub matAdd_sub_cancel matSub_zero_left matSub_congr_matEq matMul_sub_left)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (nat_scale_add nat_scale_congr)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (isCommRatAlg regRep subst_regRep regRep_congr_matEq regRep_neg regRep_stdCol
   stdCol subst_stdCol stdCol_off colOfMat_at matMul_stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

/-- The `2 × 2` sign diagonal `diag(1, -1) = 2 (e_0 e_0^T) - I_2`. -/
def quadraticSignMat {n : ℕ} : PTm n :=
  matSub (scaleMat (natCode two) (matMul (stdCol two zero) (stdRow two zero) two one two) two two)
    (identityMat two) two two

ipra_subst quadraticSignMat

/-- The block-diagonal involution `diag(I_h, -I_h)` on dimension `two * h`. -/
def quadraticBlockInvolution {n : ℕ} (h : PTm n) : PTm n :=
  matKron quadraticSignMat (identityMat h) two two h h

ipra_subst quadraticBlockInvolution [RationalKroneckerProduct.subst_matKron, subst_quadraticSignMat, subst_identityMat]

/-- Predicate asserting that every basis matrix `entry Ep j` (`j < d`) shifts the two
blocks of width `h` by `entry Eq (rem j h)` with wrap carry `B`. -/
def isQuadraticBlockTable {n : ℕ} (Ep Eq B h d : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    shifts (entry (Syn.shift Ep) (var 0))
      (entry (Syn.shift Eq) (rem (var 0) (Syn.shift h)))
      (Syn.shift B) two (Syn.shift h) (Syn.shift d) (quo (var 0) (Syn.shift h)))

ipra_subst isQuadraticBlockTable [subst_shifts, subst_entry, quo, rem]

theorem isQuadraticBlockTable_at {n : ℕ} {Γ : List (Fm PTm n)} {Ep Eq B h d j : PTm n}
    (htab : Γ ⊢[PRAAx] isQuadraticBlockTable Ep Eq B h d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] shifts (entry Ep j) (entry Eq (rem j h)) B two h d (quo j h) := by
  ipra_elim htab at j with [hj] using [isQuadraticBlockTable, subst_shifts, subst_entry, quo, rem]

section AlgebraicIdentities

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem lt_two_cases {u : PTm n} (hu : Γ ⊢[PRAAx] lt u two) :
    Γ ⊢[PRAAx] (u ≐ zero) ⋎ (u ≐ one) := by
  ipra_rcases zero_or_succ u as hz | hs with [hu]
  · exact .orI₁ hz
  · ipra_rcases zero_or_succ (pred u) as hp0 | hp1 with [hu, hs]
    · exact .orI₂ (hs.eqTrans (congrSucc hp0))
    · have h2u : _ ⊢[PRAAx] le two u :=
        le_congr (.eqRefl two)
          ((by ipra_ring : _ ⊢[PRAAx] two + pred (pred u) ≐ succ (succ (pred (pred u)))).eqTrans
            ((congrSucc hp1.eqSymm).eqTrans hs.eqSymm))
          (le_add_right two (pred (pred u)))
      exact .botE _ (lt_irrefl two Fm.bot (lt_of_le_of_lt h2u hu))

private theorem stdRow_zero_stdCol_one :
    Γ ⊢[PRAAx] matEq (matMul (stdRow two zero) (stdCol two one) one two one)
      (zeroMat one one) one one := by
  have hz : Γ ⊢[PRAAx] lt (zero : PTm n) one := le_refl one
  have h0lt2 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
  have h1lt2 : Γ ⊢[PRAAx] lt (one : PTm n) two := le_refl two
  have hne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt hz
  have hcol := matMul_stdCol (stdRow two zero) one two one h1lt2
  unfold RationalMatrixAlgebra.matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj] with [hcol, hz, h0lt2, h1lt2, hne] using [subst_rationalEq, subst_cell,
    subst_matMul, subst_stdRow, subst_stdCol, RationalBlockTriangular.subst_zeroMat]
  have hi0 : _ ⊢[PRAAx] var 1 ≐ zero := le_antisymm (Common.le_of_lt_succ hi) (zero_le _)
  have hj0 : _ ⊢[PRAAx] var 0 ≐ zero := le_antisymm (Common.le_of_lt_succ hj) (zero_le _)
  ipra_rw [hi0, hj0] using [subst_rationalEq, subst_cell]
  exact rationalEq_trans (matEq_at hcol hz hz) (rationalEq_of_eq (
    (colOfMat_at (stdRow two zero) one one zero hz).eqTrans
      ((transpose_lookup (stdCol two zero) two one zero one hz h1lt2).eqTrans
        ((stdCol_off two zero one h1lt2 h0lt2 (Order.ne_symm hne)).eqTrans
          (zeroMat_at one one zero zero hz hz).eqSymm))))

private theorem two_scale (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode two) A M N) (matAdd A A M N) M N :=
  ipra_chain matEq_trans [
    nat_scale_congr A M N (by ipra_ring : Γ ⊢[PRAAx] two ≐ one + one),
    matEq_symm (nat_scale_add one one A M N),
    matAdd_congr_matEq (scaleMat_one A M N) (scaleMat_one A M N)]

private theorem quadraticSignMat_integral :
    Γ ⊢[PRAAx] integerRect quadraticSignMat two two := by
  have h0lt2 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
  have hp := integer_mul (integer_column (j := zero) (integer_identity two) h0lt2)
    (integer_stdRow (i := zero) h0lt2)
  exact integer_add (integer_scale two hp) (integer_neg (integer_identity two))

private theorem quadraticSignMat_col_zero :
    Γ ⊢[PRAAx] matEq (matMul quadraticSignMat (stdCol two zero) two two one)
      (stdCol two zero) two one := by
  have h0lt2 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
  let e0 : PTm n := stdCol two zero
  let r0 : PTm n := stdRow two zero
  have hP0 : Γ ⊢[PRAAx] matEq (matMul (matMul e0 r0 two one two) e0 two two one) e0 two one :=
    ipra_chain matEq_trans [
      matMul_assoc e0 r0 e0 two one two one,
      matMul_congr_right e0 two one one (standard_pair h0lt2),
      matMul_id_right e0 two one]
  exact ipra_chain matEq_trans [
    matMul_sub_left (scaleMat (natCode two) (matMul e0 r0 two one two) two two)
      (identityMat two) e0 two two one,
    matSub_congr_matEq
      (ipra_chain matEq_trans [
        scaleMat_mul_right (natCode two) (matMul e0 r0 two one two) e0 two two one,
        scaleMat_congr_matEq (rationalEq_refl _) hP0,
        two_scale e0 two one])
      (matMul_id_left e0 two one),
    by ipra_mat_expr]

private theorem quadraticSignMat_col_one :
    Γ ⊢[PRAAx] matEq (matMul quadraticSignMat (stdCol two one) two two one)
      (matNeg (stdCol two one) two one) two one := by
  let e0 : PTm n := stdCol two zero
  let r0 : PTm n := stdRow two zero
  let e1 : PTm n := stdCol two one
  have hP1 : Γ ⊢[PRAAx] matEq (matMul (matMul e0 r0 two one two) e1 two two one)
      (zeroMat two one) two one :=
    ipra_chain matEq_trans [
      matMul_assoc e0 r0 e1 two one two one,
      matMul_congr_right e0 two one one stdRow_zero_stdCol_one,
      matMul_zero_right two one one e0]
  have h2z : Γ ⊢[PRAAx] matEq (scaleMat (natCode two) (zeroMat two one) two one)
      (zeroMat two one) two one :=
    matEq_trans (two_scale (zeroMat two one) two one) (by ipra_mat_expr)
  exact ipra_chain matEq_trans [
    matMul_sub_left (scaleMat (natCode two) (matMul e0 r0 two one two) two two)
      (identityMat two) e1 two two one,
    matSub_congr_matEq
      (ipra_chain matEq_trans [
        scaleMat_mul_right (natCode two) (matMul e0 r0 two one two) e1 two two one,
        scaleMat_congr_matEq (rationalEq_refl _) hP1,
        h2z])
      (matMul_id_left e1 two one),
    matSub_zero_left e1 two one]

private theorem quadraticSignMat_add_id :
    Γ ⊢[PRAAx] matEq (matAdd quadraticSignMat (identityMat two) two two)
      (scaleMat (natCode two) (matMul (stdCol two zero) (stdRow two zero) two one two) two two)
      two two :=
  matAdd_sub_cancel _ (identityMat two) two two

private theorem quadraticSignMat_sq :
    Γ ⊢[PRAAx] matEq (matMul quadraticSignMat quadraticSignMat two two two)
      (identityMat two) two two := by
  apply RationalMatrixAlgebra.matEq_of_action
  unfold RationalMatrixAlgebra.sameAction
  ipra_enter [hj] with [] using [subst_matEq, subst_matMul, subst_quadraticSignMat,
    subst_identityMat, subst_stdCol]
  ipra_rcases lt_two_cases hj as h0 | h1
  · ipra_rw [h0] using [subst_matEq, subst_matMul, subst_stdCol]
    exact ipra_chain matEq_trans [
      matMul_assoc quadraticSignMat quadraticSignMat (stdCol two zero) two two two one,
      matMul_congr_right quadraticSignMat two two one quadraticSignMat_col_zero,
      quadraticSignMat_col_zero,
      matEq_symm (matMul_id_left (stdCol two zero) two one)]
  · ipra_rw [h1] using [subst_matEq, subst_matMul, subst_stdCol]
    exact ipra_chain matEq_trans [
      matMul_assoc quadraticSignMat quadraticSignMat (stdCol two one) two two two one,
      matMul_congr_right quadraticSignMat two two one quadraticSignMat_col_one,
      matMul_neg_right quadraticSignMat (stdCol two one) two two one,
      matNeg_congr_matEq quadraticSignMat_col_one,
      matNeg_neg (stdCol two one) two one,
      matEq_symm (matMul_id_left (stdCol two one) two one)]

private theorem involution_integral_two (h : PTm n) :
    Γ ⊢[PRAAx] integerRect (quadraticBlockInvolution h) (two * h) (two * h) :=
  integer_kron quadraticSignMat_integral (integer_identity h)

theorem quadraticBlockInvolution_integral {h d : PTm n} (dim : Γ ⊢[PRAAx] d ≐ two * h) :
    Γ ⊢[PRAAx] integerRect (quadraticBlockInvolution h) d d := by
  ipra_rw [dim] using [subst_integerRect]
  exact involution_integral_two h

private theorem involution_block_zero_two (h : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (quadraticBlockInvolution h) (inclusion two h) (two * h) (two * h) h)
      (inclusion two h) (two * h) h := by
  have h1 : Γ ⊢[PRAAx] matEq
      (matMul (quadraticBlockInvolution h) (inclusion two h) (two * h) (two * h) (one * h))
      (inclusion two h) (two * h) (one * h) :=
    ipra_chain matEq_trans [
      matMul_matKron quadraticSignMat (identityMat h) (stdCol two zero) (identityMat h)
        two two one h h h,
      matKron_congr_matEq quadraticSignMat_col_zero (matMul_id_left (identityMat h) h h)]
  ipra_rw [one_mul h] at h1 using [subst_matEq, subst_matMul, subst_inclusion]
  exact h1

theorem quadraticBlockInvolution_block_zero {h d : PTm n} (dim : Γ ⊢[PRAAx] d ≐ two * h) :
    Γ ⊢[PRAAx] matEq (matMul (quadraticBlockInvolution h) (inclusion two h) d d h)
      (inclusion two h) d h := by
  ipra_rw [dim] using [subst_matEq, subst_matMul]
  exact involution_block_zero_two h

private theorem involution_block_one_two (h : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (quadraticBlockInvolution h) (block two h one) (two * h) (two * h) h)
      (matNeg (block two h one) (two * h) h) (two * h) h := by
  have h1 : Γ ⊢[PRAAx] matEq
      (matMul (quadraticBlockInvolution h) (block two h one) (two * h) (two * h) (one * h))
      (matNeg (block two h one) (two * h) (one * h)) (two * h) (one * h) :=
    ipra_chain matEq_trans [
      matMul_matKron quadraticSignMat (identityMat h) (stdCol two one) (identityMat h)
        two two one h h h,
      matKron_congr_matEq quadraticSignMat_col_one (matMul_id_left (identityMat h) h h),
      matKron_neg_left (stdCol two one) (identityMat h) two one h h]
  ipra_rw [one_mul h] at h1 using
    [subst_matEq, subst_matMul, RationalBlockTriangular.subst_matNeg, subst_block]
  exact h1

theorem quadraticBlockInvolution_block_one {h d : PTm n} (dim : Γ ⊢[PRAAx] d ≐ two * h) :
    Γ ⊢[PRAAx] matEq (matMul (quadraticBlockInvolution h) (block two h one) d d h)
      (matNeg (block two h one) d h) d h := by
  ipra_rw [dim] using [subst_matEq, subst_matMul, RationalBlockTriangular.subst_matNeg]
  exact involution_block_one_two h

theorem inclusion_two_stdCol_zero {h d : PTm n} (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ two * h) :
    Γ ⊢[PRAAx] matEq (matMul (inclusion two h) (stdCol h zero) d h one)
      (stdCol d zero) d one := by
  have h0 := block_standard (n := two) (h := h) (d := d) (s := zero) (k := zero)
    (by ipra_le!) dim hh
  ipra_rw [zero_mul h, zero_add zero] at h0 using [subst_matEq, subst_stdCol]
  exact h0

theorem quadraticBlockInvolution_fixes_unit {h d : PTm n} (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ two * h) :
    Γ ⊢[PRAAx] matEq (matMul (quadraticBlockInvolution h) (stdCol d zero) d d one)
      (stdCol d zero) d one := by
  have hunit := inclusion_two_stdCol_zero hh dim
  exact ipra_chain matEq_trans [
    matMul_congr_right (quadraticBlockInvolution h) d d one (matEq_symm hunit),
    matEq_symm (matMul_assoc (quadraticBlockInvolution h) (inclusion two h) (stdCol h zero)
      d d h one),
    matMul_congr_left (stdCol h zero) d h one (quadraticBlockInvolution_block_zero dim),
    hunit]

theorem quadraticBlockInvolution_period {h d : PTm n} (dim : Γ ⊢[PRAAx] d ≐ two * h) :
    Γ ⊢[PRAAx] matEq (power (quadraticBlockInvolution h) d two)
      (identityMat d) d d := by
  ipra_rw [dim] using [subst_matEq, RationalCyclicAction.subst_power, subst_identityMat]
  let S := quadraticBlockInvolution h
  have hp2 : Γ ⊢[PRAAx] matEq (power S (two * h) two) (matMul S S (two * h) (two * h) (two * h))
      (two * h) (two * h) := by
    ipra_rw [power_succ, power_succ, power_zero] using [subst_matEq, subst_matMul]
    exact matMul_congr_right S (two * h) (two * h) (two * h)
      (matMul_id_right S (two * h) (two * h))
  exact ipra_chain matEq_trans [
    hp2,
    matMul_matKron quadraticSignMat (identityMat h) quadraticSignMat (identityMat h)
      two two two h h h,
    matKron_congr_matEq quadraticSignMat_sq (matMul_id_left (identityMat h) h h),
    matKron_id two h]

theorem quadraticBlockInvolution_axis {h d X : PTm n} (dim : Γ ⊢[PRAAx] d ≐ two * h)
    (fix : Γ ⊢[PRAAx] matEq (matMul (quadraticBlockInvolution h) X d d one) X d one) :
    Γ ⊢[PRAAx] matEq (matMul (inclusion two h)
        (matMul (projection two h) X h d one) d h one) X d one := by
  ipra_rw [dim] at fix using [subst_matEq, subst_matMul]
  ipra_rw [dim] using [subst_matEq, subst_matMul]
  let d' := two * h
  let S := quadraticBlockInvolution h
  have hIP : Γ ⊢[PRAAx] matEq (matMul (inclusion two h) (projection two h) d' h d')
      (matKron (matMul (stdCol two zero) (stdRow two zero) two one two) (identityMat h)
        two two h h) d' d' := by
    have hmul := matMul_matKron (Γ := Γ) (stdCol two zero) (identityMat h) (stdRow two zero) (identityMat h)
      two one two h h h
    ipra_rw [one_mul h] at hmul using [subst_matEq, subst_matMul]
    exact matEq_trans hmul (matKron_congr_matEq (matEq_refl _ two two)
      (matMul_id_left (identityMat h) h h))
  have hsum : Γ ⊢[PRAAx] matEq (matAdd S (identityMat d') d' d')
      (scaleMat (natCode two) (matMul (inclusion two h) (projection two h) d' h d') d' d') d' d' :=
    ipra_chain matEq_trans [
      matAdd_congr_matEq (matEq_refl S d' d') (matEq_symm (matKron_id two h)),
      matEq_symm (matKron_add_left quadraticSignMat (identityMat two) (identityMat h) two two h h),
      matKron_congr_matEq quadraticSignMat_add_id (matEq_refl (identityMat h) h h),
      matKron_scale_left (natCode two) (matMul (stdCol two zero) (stdRow two zero) two one two)
        (identityMat h) two two h h,
      scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm hIP)]
  have h2lhs : Γ ⊢[PRAAx] matEq
      (scaleMat (natCode two) (matMul (inclusion two h) (matMul (projection two h) X h d' one) d' h one) d' one)
      (matMul (matAdd S (identityMat d') d' d') X d' d' one) d' one :=
    ipra_chain matEq_trans [
      scaleMat_congr_matEq (rationalEq_refl _)
        (matEq_symm (matMul_assoc (inclusion two h) (projection two h) X d' h d' one)),
      matEq_symm (scaleMat_mul_right (natCode two) (matMul (inclusion two h) (projection two h) d' h d') X d' d' one),
      matMul_congr_left X d' d' one (matEq_symm hsum)]
  have h2rhs : Γ ⊢[PRAAx] matEq (matMul (matAdd S (identityMat d') d' d') X d' d' one)
      (scaleMat (natCode two) X d' one) d' one :=
    ipra_chain matEq_trans [
      matMul_add_left S (identityMat d') X d' d' one,
      matAdd_congr_matEq fix (matMul_id_left X d' one),
      matAdd_congr_matEq (matEq_symm (scaleMat_one X d' one)) (matEq_symm (scaleMat_one X d' one)),
      nat_scale_add one one X d' one,
      nat_scale_congr X d' one (by ipra_ring : Γ ⊢[PRAAx] one + one ≐ two)]
  exact cancel_scale Common.one_le_two (matEq_trans h2lhs h2rhs)

/-- First-block regular representation identity for any degree-2 block-shift algebra,
proved directly via `algMul_comm` and `isQuadraticBlockTable_at` with zero induction on `Y`. -/
theorem quadraticBlock_firstBlock_regular {Ep ep Eq eq B h d : PTm n} (Y : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ two * h)
    (halg_p : Γ ⊢[PRAAx] isCommRatAlg Ep ep d) (halg_q : Γ ⊢[PRAAx] isCommRatAlg Eq eq h)
    (htab : Γ ⊢[PRAAx] isQuadraticBlockTable Ep Eq B h d) :
    Γ ⊢[PRAAx] matEq (regRep Ep d (matMul (inclusion two h) Y d h one))
      (matKron (identityMat two) (regRep Eq h Y) two two h h) d d := by
  apply RationalMatrixAlgebra.matEq_of_action
  unfold RationalMatrixAlgebra.sameAction
  ipra_enter [hj] with [hh, dim, halg_p, halg_q, htab] using
    [subst_matEq, subst_matMul, subst_regRep, subst_inclusion, subst_identityMat,
     RationalKroneckerProduct.subst_matKron, subst_stdCol]
  let Ep' := Syn.shift Ep
  let Eq' := Syn.shift Eq
  let B' := Syn.shift B
  let h' := Syn.shift h
  let d' := Syn.shift d
  let Y' := Syn.shift Y
  let u := quo (var 0) h'
  let c := rem (var 0) h'
  have hu : _ ⊢[PRAAx] lt u two := kron_quo_lt (lt_congr (.eqRefl _) dim hj)
  have hc : _ ⊢[PRAAx] lt c h' := (div_mod_at (x := var 0) (Common.pos_of_one_le hh)).andE₂
  have hcol := RationalBlockShift.standard (N := two) (h := h') (d := d') dim hh hj
  have hshift_p := step_at (isQuadraticBlockTable_at htab hj) (u := zero) (by ipra_le!)
  have hu_dm := Division.div_mod_of_lt (.eqRefl two) hu
  unfold RationalBlockShift.step at hshift_p
  ipra_rw [add_zero u, hu_dm.andE₂, hu_dm.andE₁] at hshift_p using [subst_matEq, subst_matMul, subst_block]
  have hstep_p : _ ⊢[PRAAx] matEq (matMul (entry Ep' (var 0)) (inclusion two h') d' d' h')
      (matMul (block two h' u) (entry Eq' c) d' h' h') d' h' :=
    matEq_trans hshift_p (matMul_congr_right (block two h' u) d' h' h' (factor_zero B' (entry Eq' c) h'))
  have hlhs : _ ⊢[PRAAx] matEq (matMul (regRep Ep' d' (matMul (inclusion two h') Y' d' h' one))
        (stdCol d' (var 0)) d' d' one)
      (matMul (block two h' u) (matMul (regRep Eq' h' Y') (stdCol h' c) h' h' one) d' h' one) d' one :=
    ipra_chain matEq_trans [
      algMul_comm halg_p (matMul (inclusion two h') Y' d' h' one) (stdCol d' (var 0)),
      matMul_congr_left _ d' d' one (regRep_stdCol Ep' d' (var 0) hj),
      matEq_symm (matMul_assoc (entry Ep' (var 0)) (inclusion two h') Y' d' d' h' one),
      matMul_congr_left Y' d' h' one hstep_p,
      matMul_assoc (block two h' u) (entry Eq' c) Y' d' h' h' one,
      matMul_congr_right (block two h' u) d' h' one (matEq_trans
        (matMul_congr_left Y' h' h' one (matEq_symm (regRep_stdCol Eq' h' c hc)))
        (algMul_comm halg_q (stdCol h' c) Y'))]
  have hrhs : (lt (var 0) (Syn.shift d) :: Γ.map Fm.shift) ⊢[PRAAx]
      matEq (matMul (matKron (identityMat two) (regRep Eq' h' Y') two two h' h')
        (stdCol d' (var 0)) d' d' one)
      (matMul (block two h' u) (matMul (regRep Eq' h' Y') (stdCol h' c) h' h' one) d' h' one) d' one := by
    have hcol' := hcol
    ipra_rw [dim] at hcol' using [subst_matEq, subst_matMul, subst_stdCol]
    ipra_rw [dim] using [subst_matEq, subst_matMul, subst_stdCol]
    have hk1 := matEq_trans
      (matMul_matKron (Γ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift)
        (identityMat two) (regRep Eq' h' Y') (stdCol two u) (identityMat h')
        two two one h' h' h')
      (matKron_congr_matEq (matMul_id_left (stdCol two u) two one)
        (matMul_id_right (regRep Eq' h' Y') h' h'))
    have hk2 := matEq_trans
      (matMul_matKron (Γ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift)
        (stdCol two u) (identityMat h') (identityMat one) (regRep Eq' h' Y')
        two one one h' h' h')
      (matKron_congr_matEq (matMul_id_right (stdCol two u) two one)
        (matMul_id_left (regRep Eq' h' Y') h' h'))
    have hk := matEq_trans hk1 (matEq_symm hk2)
    ipra_rw [one_mul h'] at hk using [subst_matEq, subst_matMul, subst_block,
      RationalKroneckerProduct.subst_matKron]
    have hkron := matEq_trans hk
      (matMul_congr_right (block two h' u) (two * h') h' h'
        (RationalMetricGraph.kron_one_left (regRep Eq' h' Y') h' h'))
    exact ipra_chain matEq_trans [
      matMul_congr_right _ (two * h') (two * h') one (matEq_symm hcol'),
      matEq_symm (matMul_assoc _ (block two h' u) (stdCol h' c) (two * h') (two * h') h' one),
      matMul_congr_left (stdCol h' c) (two * h') h' one hkron,
      matMul_assoc (block two h' u) (regRep Eq' h' Y') (stdCol h' c) (two * h') h' h' one]
  exact matEq_trans hlhs (matEq_symm hrhs)

private theorem rem_zero_zero : Γ ⊢[PRAAx] rem (zero + zero) two ≐ zero :=
  (rem_of_eq (add_zero zero)).eqTrans (rem_zero two)

private theorem rem_zero_one : Γ ⊢[PRAAx] rem (zero + one) two ≐ one :=
  (rem_of_eq (zero_add one)).eqTrans (rem_self_succ one)

private theorem rem_one_zero : Γ ⊢[PRAAx] rem (one + zero) two ≐ one :=
  (rem_of_eq (add_zero one)).eqTrans (rem_self_succ one)

private theorem rem_one_one : Γ ⊢[PRAAx] rem (one + one) two ≐ zero :=
  (rem_of_eq (by ipra_ring : Γ ⊢[PRAAx] one + one ≐ zero + two * one)).eqTrans
    ((Division.rem_add_mul zero two one).eqTrans (rem_zero two))

private theorem block_congr (N h d : PTm n) {a b : PTm n} (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] matEq (block N h a) (block N h b) d h := by
  ipra_rw [hab] using [subst_matEq, subst_block]
  exact matEq_refl (block N h b) d h

/-- `quadraticBlockInvolution h` preserves multiplication in any degree-2 block-shift algebra. -/
theorem quadraticBlock_respects_involution {Ep Eq B h d : PTm n}
    (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ two * h)
    (htab : Γ ⊢[PRAAx] isQuadraticBlockTable Ep Eq B h d) :
    Γ ⊢[PRAAx] respects Ep (quadraticBlockInvolution h) d := by
  unfold respects
  ipra_enter [hj] with [hh, dim, htab] using
    [subst_matEq, subst_matMul, subst_regRep, subst_stdCol, subst_quadraticBlockInvolution]
  let Ep' := Syn.shift Ep
  let Eq' := Syn.shift Eq
  let B' := Syn.shift B
  let h' := Syn.shift h
  let d' := Syn.shift d
  let S' := quadraticBlockInvolution h'
  let s := quo (var 0) h'
  let b := rem (var 0) h'
  have hs : _ ⊢[PRAAx] lt s two := kron_quo_lt (lt_congr (.eqRefl _) dim hj)
  have hcol_j := RationalBlockShift.standard (N := two) (h := h') (d := d') dim hh hj
  have hshift := isQuadraticBlockTable_at htab hj
  apply RationalMatrixAlgebra.matEq_of_action
  unfold RationalMatrixAlgebra.sameAction
  ipra_enter [hk] with [hh, dim, hs, hcol_j, hshift, hj] using
    [subst_matEq, subst_matMul, subst_regRep, subst_stdCol, subst_quadraticBlockInvolution,
     subst_entry, quo, rem, subst_shifts, RationalBlockCarry.subst_factor]
  let Ep'' := Syn.shift Ep'
  let Eq'' := Syn.shift Eq'
  let B'' := Syn.shift B'
  let h'' := Syn.shift h'
  let d'' := Syn.shift d'
  let S'' := quadraticBlockInvolution h''
  let j'' : PTm (n + 1 + 1) := var 1
  let k'' : PTm (n + 1 + 1) := var 0
  let s'' := quo j'' h''
  let b'' := rem j'' h''
  let u := quo k'' h''
  let c := rem k'' h''
  have hu : _ ⊢[PRAAx] lt u two := kron_quo_lt (lt_congr (.eqRefl _) dim hk)
  have hcol_k := RationalBlockShift.standard (N := two) (h := h'') (d := d'') dim hh hk
  have hstep := step_at hshift hu
  unfold RationalBlockShift.step at hstep
  let F := factor B'' (entry Eq'' b'') h'' (quo (s'' + u) two)
  let Z := matMul F (stdCol h'' c) h'' h'' one
  have hreg_j := regRep_stdCol Ep'' d'' j'' hj
  have hS_e0 : _ ⊢[PRAAx] matEq (matMul S'' (stdCol d'' j'') d'' d'' one)
      (matMul S'' (matMul (block two h'' s'') (stdCol h'' b'') d'' h'' one) d'' d'' one) d'' one :=
    matMul_congr_right S'' d'' d'' one (matEq_symm hcol_j)
  have hprod_pos : _ ⊢[PRAAx] matEq (matMul (matMul (entry Ep'' j'') S'' d'' d'' d'') (stdCol d'' k'') d'' d'' one)
      (matMul (entry Ep'' j'') (matMul S'' (matMul (block two h'' u) (stdCol h'' c) d'' h'' one) d'' d'' one) d'' d'' one) d'' one :=
    ipra_chain matEq_trans [
      matMul_assoc (entry Ep'' j'') S'' (stdCol d'' k'') d'' d'' d'' one,
      matMul_congr_right (entry Ep'' j'') d'' d'' one
        (matMul_congr_right S'' d'' d'' one (matEq_symm hcol_k))]
  have hrhs_pos : _ ⊢[PRAAx] matEq (matMul (matMul S'' (entry Ep'' j'') d'' d'' d'') (stdCol d'' k'') d'' d'' one)
      (matMul S'' (matMul (block two h'' (rem (s'' + u) two)) Z d'' h'' one) d'' d'' one) d'' one :=
    ipra_chain matEq_trans [
      matMul_assoc S'' (entry Ep'' j'') (stdCol d'' k'') d'' d'' d'' one,
      matMul_congr_right S'' d'' d'' one (ipra_chain matEq_trans [
        matMul_congr_right (entry Ep'' j'') d'' d'' one (matEq_symm hcol_k),
        matEq_symm (matMul_assoc (entry Ep'' j'') (block two h'' u) (stdCol h'' c) d'' d'' h'' one),
        matMul_congr_left (stdCol h'' c) d'' h'' one hstep,
        matMul_assoc (block two h'' (rem (s'' + u) two)) F (stdCol h'' c) d'' h'' h'' one])]
  have hb0 := quadraticBlockInvolution_block_zero (h := h'') dim
  have hb1 := quadraticBlockInvolution_block_one (h := h'') dim
  have hS_pos {Δ : List (Fm PTm (n + 1 + 1))} {a : PTm (n + 1 + 1)}
      (ha : Δ ⊢[PRAAx] a ≐ zero)
      (hb : Δ ⊢[PRAAx] matEq (matMul S'' (inclusion two h'') d'' d'' h'') (inclusion two h'') d'' h'') :
      Δ ⊢[PRAAx] matEq (matMul S'' (block two h'' a) d'' d'' h'') (block two h'' a) d'' h'' :=
    ipra_chain matEq_trans [
      matMul_congr_right S'' d'' d'' h'' (block_congr two h'' d'' ha),
      hb,
      block_congr two h'' d'' ha.eqSymm]
  have hS_neg {Δ : List (Fm PTm (n + 1 + 1))} {a : PTm (n + 1 + 1)}
      (ha : Δ ⊢[PRAAx] a ≐ one)
      (hb : Δ ⊢[PRAAx] matEq (matMul S'' (block two h'' one) d'' d'' h'') (matNeg (block two h'' one) d'' h'') d'' h'') :
      Δ ⊢[PRAAx] matEq (matMul S'' (block two h'' a) d'' d'' h'') (matNeg (block two h'' a) d'' h'') d'' h'' :=
    ipra_chain matEq_trans [
      matMul_congr_right S'' d'' d'' h'' (block_congr two h'' d'' ha),
      hb,
      matNeg_congr_matEq (block_congr two h'' d'' ha.eqSymm)]
  have hES_pos {Δ : List (Fm PTm (n + 1 + 1))}
      (hp : Δ ⊢[PRAAx] matEq (matMul (matMul (entry Ep'' j'') S'' d'' d'' d'') (stdCol d'' k'') d'' d'' one)
        (matMul (entry Ep'' j'') (matMul S'' (matMul (block two h'' u) (stdCol h'' c) d'' h'' one) d'' d'' one) d'' d'' one) d'' one)
      (hst : Δ ⊢[PRAAx] matEq (matMul (entry Ep'' j'') (block two h'' u) d'' d'' h'')
        (matMul (block two h'' (rem (s'' + u) two)) F d'' h'' h'') d'' h'')
      (hSu : Δ ⊢[PRAAx] matEq (matMul S'' (block two h'' u) d'' d'' h'') (block two h'' u) d'' h'') :
      Δ ⊢[PRAAx] matEq (matMul (matMul (entry Ep'' j'') S'' d'' d'' d'') (stdCol d'' k'') d'' d'' one)
        (matMul (block two h'' (rem (s'' + u) two)) Z d'' h'' one) d'' one :=
    ipra_chain matEq_trans [
      hp,
      matMul_congr_right (entry Ep'' j'') d'' d'' one
        (matEq_trans (matEq_symm (matMul_assoc S'' (block two h'' u) (stdCol h'' c) d'' d'' h'' one))
          (matMul_congr_left (stdCol h'' c) d'' h'' one hSu)),
      matEq_symm (matMul_assoc (entry Ep'' j'') (block two h'' u) (stdCol h'' c) d'' d'' h'' one),
      matMul_congr_left (stdCol h'' c) d'' h'' one hst,
      matMul_assoc (block two h'' (rem (s'' + u) two)) F (stdCol h'' c) d'' h'' h'' one]
  have hES_neg {Δ : List (Fm PTm (n + 1 + 1))}
      (hp : Δ ⊢[PRAAx] matEq (matMul (matMul (entry Ep'' j'') S'' d'' d'' d'') (stdCol d'' k'') d'' d'' one)
        (matMul (entry Ep'' j'') (matMul S'' (matMul (block two h'' u) (stdCol h'' c) d'' h'' one) d'' d'' one) d'' d'' one) d'' one)
      (hst : Δ ⊢[PRAAx] matEq (matMul (entry Ep'' j'') (block two h'' u) d'' d'' h'')
        (matMul (block two h'' (rem (s'' + u) two)) F d'' h'' h'') d'' h'')
      (hSu : Δ ⊢[PRAAx] matEq (matMul S'' (block two h'' u) d'' d'' h'') (matNeg (block two h'' u) d'' h'') d'' h'') :
      Δ ⊢[PRAAx] matEq (matMul (matMul (entry Ep'' j'') S'' d'' d'' d'') (stdCol d'' k'') d'' d'' one)
        (matNeg (matMul (block two h'' (rem (s'' + u) two)) Z d'' h'' one) d'' one) d'' one :=
    ipra_chain matEq_trans [
      hp,
      matMul_congr_right (entry Ep'' j'') d'' d'' one
        (matEq_trans (matEq_symm (matMul_assoc S'' (block two h'' u) (stdCol h'' c) d'' d'' h'' one))
          (matEq_trans (matMul_congr_left (stdCol h'' c) d'' h'' one hSu)
            (matMul_neg_left (block two h'' u) (stdCol h'' c) d'' h'' one))),
      matMul_neg_right (entry Ep'' j'') _ d'' d'' one,
      matNeg_congr_matEq (ipra_chain matEq_trans [
        matEq_symm (matMul_assoc (entry Ep'' j'') (block two h'' u) (stdCol h'' c) d'' d'' h'' one),
        matMul_congr_left (stdCol h'' c) d'' h'' one hst,
        matMul_assoc (block two h'' (rem (s'' + u) two)) F (stdCol h'' c) d'' h'' h'' one])]
  have hSE_pos {Δ : List (Fm PTm (n + 1 + 1))}
      (hr : Δ ⊢[PRAAx] matEq (matMul (matMul S'' (entry Ep'' j'') d'' d'' d'') (stdCol d'' k'') d'' d'' one)
        (matMul S'' (matMul (block two h'' (rem (s'' + u) two)) Z d'' h'' one) d'' d'' one) d'' one)
      (hSr : Δ ⊢[PRAAx] matEq (matMul S'' (block two h'' (rem (s'' + u) two)) d'' d'' h'')
        (block two h'' (rem (s'' + u) two)) d'' h'') :
      Δ ⊢[PRAAx] matEq (matMul (matMul S'' (entry Ep'' j'') d'' d'' d'') (stdCol d'' k'') d'' d'' one)
        (matMul (block two h'' (rem (s'' + u) two)) Z d'' h'' one) d'' one :=
    ipra_chain matEq_trans [
      hr,
      matEq_symm (matMul_assoc S'' (block two h'' (rem (s'' + u) two)) Z d'' d'' h'' one),
      matMul_congr_left Z d'' h'' one hSr]
  have hSE_neg {Δ : List (Fm PTm (n + 1 + 1))}
      (hr : Δ ⊢[PRAAx] matEq (matMul (matMul S'' (entry Ep'' j'') d'' d'' d'') (stdCol d'' k'') d'' d'' one)
        (matMul S'' (matMul (block two h'' (rem (s'' + u) two)) Z d'' h'' one) d'' d'' one) d'' one)
      (hSr : Δ ⊢[PRAAx] matEq (matMul S'' (block two h'' (rem (s'' + u) two)) d'' d'' h'')
        (matNeg (block two h'' (rem (s'' + u) two)) d'' h'') d'' h'') :
      Δ ⊢[PRAAx] matEq (matMul (matMul S'' (entry Ep'' j'') d'' d'' d'') (stdCol d'' k'') d'' d'' one)
        (matNeg (matMul (block two h'' (rem (s'' + u) two)) Z d'' h'' one) d'' one) d'' one :=
    ipra_chain matEq_trans [
      hr,
      matEq_symm (matMul_assoc S'' (block two h'' (rem (s'' + u) two)) Z d'' d'' h'' one),
      matMul_congr_left Z d'' h'' one hSr,
      matMul_neg_left (block two h'' (rem (s'' + u) two)) Z d'' h'' one]
  have hs'' : (lt (var 0) (Syn.shift (Syn.shift d)) :: lt (var 1) (Syn.shift (Syn.shift d)) ::
      Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx] lt s'' two :=
    kron_quo_lt (lt_congr (.eqRefl _) dim hj)
  ipra_rcases lt_two_cases hs'' as hs0 | hs1
  · have hSj : _ ⊢[PRAAx] matEq (matMul S'' (stdCol d'' j'') d'' d'' one) (stdCol d'' j'') d'' one :=
      ipra_chain matEq_trans [
        hS_e0.wk,
        matEq_symm (matMul_assoc S'' (block two h'' s'') (stdCol h'' b'') d'' d'' h'' one),
        matMul_congr_left (stdCol h'' b'') d'' h'' one (hS_pos hs0 hb0.wk),
        hcol_j.wk]
    have hL_reg : _ ⊢[PRAAx] matEq (regRep Ep'' d'' (matMul S'' (stdCol d'' j'') d'' d'' one))
        (entry Ep'' j'') d'' d'' :=
      matEq_trans (regRep_congr_matEq hSj) hreg_j.wk
    ipra_rcases lt_two_cases hu.wk as hu0 | hu1
    · have hsu : _ ⊢[PRAAx] rem (s'' + u) two ≐ zero :=
        (rem_of_eq (congrAdd hs0.wk hu0)).eqTrans rem_zero_zero
      exact ipra_chain matEq_trans [
        matMul_congr_left (stdCol d'' k'') d'' d'' one (matMul_congr_left S'' d'' d'' d'' hL_reg.wk),
        hES_pos hprod_pos.wk.wk hstep.wk.wk (hS_pos hu0 hb0.wk.wk),
        matEq_symm (hSE_pos hrhs_pos.wk.wk (hS_pos hsu hb0.wk.wk)),
        matMul_congr_left (stdCol d'' k'') d'' d'' one (matMul_congr_right S'' d'' d'' d'' (matEq_symm hreg_j.wk.wk))]
    · have hsu : _ ⊢[PRAAx] rem (s'' + u) two ≐ one :=
        (rem_of_eq (congrAdd hs0.wk hu1)).eqTrans rem_zero_one
      exact ipra_chain matEq_trans [
        matMul_congr_left (stdCol d'' k'') d'' d'' one (matMul_congr_left S'' d'' d'' d'' hL_reg.wk),
        hES_neg hprod_pos.wk.wk hstep.wk.wk (hS_neg hu1 hb1.wk.wk),
        matEq_symm (hSE_neg hrhs_pos.wk.wk (hS_neg hsu hb1.wk.wk)),
        matMul_congr_left (stdCol d'' k'') d'' d'' one (matMul_congr_right S'' d'' d'' d'' (matEq_symm hreg_j.wk.wk))]
  · have hSj : _ ⊢[PRAAx] matEq (matMul S'' (stdCol d'' j'') d'' d'' one) (matNeg (stdCol d'' j'') d'' one) d'' one :=
      ipra_chain matEq_trans [
        hS_e0.wk,
        matEq_symm (matMul_assoc S'' (block two h'' s'') (stdCol h'' b'') d'' d'' h'' one),
        matMul_congr_left (stdCol h'' b'') d'' h'' one (hS_neg hs1 hb1.wk),
        matMul_neg_left (block two h'' s'') (stdCol h'' b'') d'' h'' one,
        matNeg_congr_matEq hcol_j.wk]
    have hL_reg : _ ⊢[PRAAx] matEq (regRep Ep'' d'' (matMul S'' (stdCol d'' j'') d'' d'' one))
        (matNeg (entry Ep'' j'') d'' d'') d'' d'' :=
      ipra_chain matEq_trans [
        regRep_congr_matEq hSj,
        regRep_neg Ep'' d'' (stdCol d'' j''),
        matNeg_congr_matEq hreg_j.wk]
    ipra_rcases lt_two_cases hu.wk as hu0 | hu1
    · have hsu : _ ⊢[PRAAx] rem (s'' + u) two ≐ one :=
        (rem_of_eq (congrAdd hs1.wk hu0)).eqTrans rem_one_zero
      exact ipra_chain matEq_trans [
        matMul_congr_left (stdCol d'' k'') d'' d'' one (matMul_congr_left S'' d'' d'' d'' hL_reg.wk),
        matMul_congr_left (stdCol d'' k'') d'' d'' one (matMul_neg_left (entry Ep'' j'') S'' d'' d'' d''),
        matMul_neg_left _ (stdCol d'' k'') d'' d'' one,
        matNeg_congr_matEq (hES_pos hprod_pos.wk.wk hstep.wk.wk (hS_pos hu0 hb0.wk.wk)),
        matEq_symm (hSE_neg hrhs_pos.wk.wk (hS_neg hsu hb1.wk.wk)),
        matMul_congr_left (stdCol d'' k'') d'' d'' one (matMul_congr_right S'' d'' d'' d'' (matEq_symm hreg_j.wk.wk))]
    · have hsu : _ ⊢[PRAAx] rem (s'' + u) two ≐ zero :=
        (rem_of_eq (congrAdd hs1.wk hu1)).eqTrans rem_one_one
      exact ipra_chain matEq_trans [
        matMul_congr_left (stdCol d'' k'') d'' d'' one (matMul_congr_left S'' d'' d'' d'' hL_reg.wk),
        matMul_congr_left (stdCol d'' k'') d'' d'' one (matMul_neg_left (entry Ep'' j'') S'' d'' d'' d''),
        matMul_neg_left _ (stdCol d'' k'') d'' d'' one,
        matNeg_congr_matEq (hES_neg hprod_pos.wk.wk hstep.wk.wk (hS_neg hu1 hb1.wk.wk)),
        matNeg_neg _ d'' one,
        matEq_symm (hSE_pos hrhs_pos.wk.wk (hS_pos hsu hb0.wk.wk)),
        matMul_congr_left (stdCol d'' k'') d'' d'' one (matMul_congr_right S'' d'' d'' d'' (matEq_symm hreg_j.wk.wk))]

end AlgebraicIdentities

section Packaging

/-- `CyclicFixedAxis` for any degree-2 block-shift extension `p / q` under
`quadraticBlockInvolution q.d = diag(I_{q.d}, -I_{q.d})`. -/
theorem quadraticBlock_cyclicFixedAxis
    {M : PRAModel} {x : M.V} {p q : OrderProgram} {B : PTm 1}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (dim : (p.d ≐ two * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isQuadraticBlockTable p.E q.E B q.d p.d ∈ theory M x) :
    CyclicFixedAxis M x p q (quadraticBlockInvolution q.d) two := by
  let S := quadraticBlockInvolution q.d
  have hh : le one q.d ∈ theory M x := ipra_fact [ord_q] => ord_q.andE₂.andE₂.andE₂.andE₂
  have hS_unit : matEq (matMul S p.e p.d p.d one) p.e p.d one ∈ theory M x :=
    ipra_fact [hh, dim, unit_p] =>
      matEq_trans (matMul_congr_right S p.d p.d one unit_p)
        (matEq_trans (quadraticBlockInvolution_fixes_unit hh dim) (matEq_symm unit_p))
  have hI_unit : matEq (matMul (inclusion two q.d) q.e p.d q.d one) p.e p.d one ∈ theory M x :=
    ipra_fact [hh, dim, unit_p, unit_q] =>
      matEq_trans (matMul_congr_right (inclusion two q.d) p.d q.d one unit_q)
        (matEq_trans (inclusion_two_stdCol_zero hh dim) (matEq_symm unit_p))
  have hgen : UnitalTransport M x p p S :=
    ⟨ord_p, ord_p, ipra_fact [dim] => quadraticBlockInvolution_integral dim, hS_unit⟩
  refine ⟨hgen, ord_q, ipra_fact [ord_q] => Common.one_le_two, dim,
    ipra_fact [hh, dim, htab] => quadraticBlock_respects_involution hh dim htab,
    ipra_fact [dim] => quadraticBlockInvolution_period dim,
    hI_unit,
    fun Y => ipra_fact [hh, dim, ord_p, ord_q, htab] =>
      quadraticBlock_firstBlock_regular Y hh dim ord_p.andE₁.andE₁ ord_q.andE₁.andE₁ htab,
    fun _ fix => ipra_fact [dim, fix] => quadraticBlockInvolution_axis dim fix⟩

/-- `CyclicInclusion` for any degree-2 block-shift extension `p / q`. -/
theorem quadraticBlock_cyclicInclusion
    {M : PRAModel} {x : M.V} {p q : OrderProgram} {B : PTm 1}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (dim : (p.d ≐ two * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isQuadraticBlockTable p.E q.E B q.d p.d ∈ theory M x) :
    CyclicInclusion M x p q (quadraticBlockInvolution q.d)
      (projection two q.d) (inclusion two q.d) two :=
  (quadraticBlock_cyclicFixedAxis ord_p ord_q dim unit_p unit_q htab).included

/-- Unconditional upper bound `(maximalCyclicQuotient p q S P two).card ≤ two`. -/
theorem quadraticBlock_maximalCyclicQuotient_card_le
    {M : PRAModel} {x : M.V} {p q : OrderProgram} {B : PTm 1}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (dim : (p.d ≐ two * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isQuadraticBlockTable p.E q.E B q.d p.d ∈ theory M x) :
    le (maximalCyclicQuotient p q (quadraticBlockInvolution q.d)
      (projection two q.d) two).card two ∈ theory M x :=
  (quadraticBlock_cyclicInclusion ord_p ord_q dim unit_p unit_q htab).maximalCyclicQuotient_card_le
    (ipra_fact [dim] => quadraticBlockInvolution_block_zero dim)

/-- Exact equality `(maximalCyclicQuotient p q S P two).card ≐ two` from any matching lower bound. -/
theorem quadraticBlock_maximalCyclicQuotient_card_eq
    {M : PRAModel} {x : M.V} {p q : OrderProgram} {B : PTm 1}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (dim : (p.d ≐ two * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isQuadraticBlockTable p.E q.E B q.d p.d ∈ theory M x)
    (hlow : le two (maximalCyclicQuotient p q (quadraticBlockInvolution q.d)
      (projection two q.d) two).card ∈ theory M x) :
    ((maximalCyclicQuotient p q (quadraticBlockInvolution q.d)
      (projection two q.d) two).card ≐ two) ∈ theory M x :=
  (quadraticBlock_cyclicInclusion ord_p ord_q dim unit_p unit_q htab).maximalCyclicQuotient_card_eq
    (ipra_fact [dim] => quadraticBlockInvolution_block_zero dim) hlow

/-- Exact equality `(maximalCyclicQuotient p q S P two).card ≐ two` combining Wave 79's
upper bound with `CyclicInclusion.index_of_base_rows`. -/
theorem quadraticBlock_maximalCyclicQuotient_card_eq_of_base_rows
    {M : PRAModel} {x : M.V} {p q : OrderProgram} {B A_s C_s r_s m β J B_r H T : PTm 1}
    {U V : PTm 2}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (dim : (p.d ≐ two * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isQuadraticBlockTable p.E q.E B q.d p.d ∈ theory M x)
    (f : Separates M x p.enlarged.E (transportMatrix p p (quadraticBlockInvolution q.d))
      p.d two A_s C_s r_s)
    (dim2 : (p.d ≐ two * (two * m)) ∈ theory M x)
    (count : le two (two * m) ∈ theory M x)
    (b : le one B_r ∈ theory M x)
    (j : le one J ∈ theory M x)
    (live : neg (matEq (matMul β q.e one q.d one) (zeroMat one one) one one) ∈ theory M x) :
    let S := quadraticBlockInvolution q.d
    let I := inclusion two q.d
    let S' := transportMatrix p p S
    let D := p.d * orbitHeightBound S' p.d two
    let J' := two * J * D
    let B' := two * B_r * D * D
    let W := relativeTrace p q S (projection two q.d) two
    let τ := matMul β W one q.d p.d
    let F := q.d * (H * succ (RationalEntryHeight.height W q.d p.d))
    let Z := p.d * (F * p.enlarged.D) + (two * m) * B'
    let t := pairingThreshold p.enlarged (RationalFunctionalPairing.form p.enlarged.E p.d τ) J' Z T
    let s := PeakPlan.choose p.enlarged (two * m) J' B' t
    let Q := s.Q (two * m) B'
    let G := (PlaceRows.orbit U V S' p.d).matrix p.d m
    (∀ k, lt k m ∈ theory M x → GaussianRowTest M x p.enlarged
      (inst2 U k (var 0)) (inst2 V k (var 0)) Q (J * Q) (Q * B_r)) →
    RationalEmbeddedLength.entries (matSub (scaleMat (natCode Q) β one q.d)
      (matMul (RationalSignedTranspose.evenPrefix G p.d m)
        (RationalCosetCode.factorMatrix p.basis I p.d q.d) one p.d q.d)
      one q.d) one q.d H ∈ theory M x →
    ((maximalCyclicQuotient p q S (projection two q.d) two).card ≐ two) ∈ theory M x := by
  intro S I S' D J' B' W τ F Z t s Q G base trace
  have c := quadraticBlock_cyclicInclusion ord_p ord_q dim unit_p unit_q htab
  have orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x :=
    ipra_fact [dim] => quadraticBlockInvolution_block_zero dim
  have hlow := c.index_of_base_rows f orig dim2 count b j live T U V base trace
  exact c.maximalCyclicQuotient_card_eq orig hlow

/-- `SelectedProjection` pairing a base `NormTag` `F₀` with the relative-norm coset reader
on any degree-2 block-shift extension `p / q`. -/
theorem quadraticBlock_residueOrbit_selectedProjection
    {M : PRAModel} {x : M.V} {p q : OrderProgram} {B k_p k_q r B₀ : PTm 1} {F₀ : PTm 2}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (dim : (p.d ≐ two * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isQuadraticBlockTable p.E q.E B q.d p.d ∈ theory M x)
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
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution q.d)) (projection two q.d) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    q.SelectedProjection p M x
      (classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀)
      (orbitReader p.enlarged q.enlarged U k_q) B₀ two :=
  (quadraticBlock_cyclicInclusion ord_p ord_q dim unit_p unit_q htab).residueOrbit_selectedProjection
    (ipra_fact [dim] => quadraticBlockInvolution_block_zero dim)
    pres_p pres_q t hr htag_one

/-- Cardinality bound `card ≤ two` for the `NormTag × orbitReader` image on `q.enlarged`
for any degree-2 block-shift extension `p / q`. -/
theorem quadraticBlock_residueOrbit_card_le
    {M : PRAModel} {x : M.V} {p q : OrderProgram} {B k_p k_q r B₀ : PTm 1} {F₀ : PTm 2}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (dim : (p.d ≐ two * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isQuadraticBlockTable p.E q.E B q.d p.d ∈ theory M x)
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
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution q.d)) (projection two q.d) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    le (q.enlarged.tagImage
      (classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀)
      (orbitReader p.enlarged q.enlarged U k_q)).card two ∈ theory M x :=
  (quadraticBlock_cyclicInclusion ord_p ord_q dim unit_p unit_q htab).residueOrbit_card_le
    (ipra_fact [dim] => quadraticBlockInvolution_block_zero dim)
    pres_p pres_q t hr htag_one

end Packaging

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFilteredHilbert90
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFilterRegular
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.InvolutiveSeparabilityFilter
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicBlockShiftFixedAxis

/-! # General-degree Lagrange separability filters for cyclic extensions

Constructs explicit integral `Separates` filters for arbitrary degree `N ≥ 1`
automorphisms of commutative rational algebras via iterated linear-factor
twisting (`twistLeft`, `twistRight`), and transports them to computed maximal
overorders `p.enlarged` via `embedOver`:

1. **Section 1 (Filter column congruence, concatenation, subtraction, and powers)**:
   - `colOfMat_hcat_left`, `colOfMat_hcat_right`, `colOfMat_matMul`, `colOfMat_matNeg`.
   - `filtered_cols_congr`, `filtered_hcat`, `filtered_sub`.
   - `respects_power` and `respects_shift_sub`.
2. **Section 2 (Linear-factor twist and binary-doubling Lagrange filter)**:
   - `twistLeft`, `twistRight`, `twistFilter_eval`.
   - `lagrangeState`, `lagrangeLeft`, `lagrangeRight`, `lagrangeProd` (column count `pw two k`).
   - `lagrangeProd_integer`, `lagrangeLeft_integer`, `lagrangeRight_integer`.
   - `lagrangeFilter_identity`, `lagrangeFilter_kill_le`, `lagrangeFilter_annihilates`.
3. **Section 3 (Public `Separates` constructors, `embedOver` transport, Bézout, and block-shift wiring)**:
   - `cyclic_separates_one`, `cyclic_separates_of_one_lagrange`,
     `cyclic_separates_of_two_lagrange`.
   - `embedOver_power_transportMatrix`, `embedOver_lagrangeProd`.
   - `enlarged_cyclic_separates_of_one_lagrange`,
     `enlarged_cyclic_separates_of_two_lagrange`,
     `enlarged_cyclic_hilbert90_of_two_lagrange`,
     `enlarged_cyclic_separates_of_coprime_lagrange_bezout`.
   - `blockShift_maximalCyclicQuotient_card_eq_of_two_lagrange`.

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.RationalArgmin (subst_rationalEq)
open LeanProofs.IPRA.Analysis.RationalBlockCarry (factor)
open LeanProofs.IPRA.Analysis.RationalBlockMatrices
  (hcatMat subst_hcatMat hcatMat_left hcatMat_right)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd subst_matAdd matAdd_assoc matAdd_congr_matEq matAdd_neg_cancel
   matAdd_zero_left matAdd_zero_right matNeg subst_matNeg matNeg_at matNeg_congr_matEq
   matMul_zero_left matMul_zero_right zeroMat subst_zeroMat)
open LeanProofs.IPRA.Analysis.RationalCyclicAction (power subst_power power_zero power_succ integralCycle)
open LeanProofs.IPRA.Analysis.RationalCyclicProduct
  (annihilates subst_annihilates filtered subst_filtered filtered_congr filtered_zero filtered_succ
   filtered_add filtered_regular respects subst_respects respects_matrix sandwich subst_sandwich
   twistedWitness)
open LeanProofs.IPRA.Analysis.RationalDivision
  (rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (inclusion projection)
open LeanProofs.IPRA.Analysis.RationalImageTransport (integer_scale)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerBasis subst_integerBasis integerRect subst_integerRect integer_add integer_hcat
   integer_mul integer_neg integer_power integer_regular integer_zero)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (cell_congr identityMat subst_identityMat matEq subst_matEq matEq_at matEq_of_eq matEq_refl
   matEq_symm matEq_trans matMul subst_matMul matMul_assoc matMul_congr_left
   matMul_congr_right matMul_id_left matMul_id_right)
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity
  (matMul_add_left matMul_add_right matMul_neg_left matMul_neg_right matNeg_neg)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_left scaleMat_one)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (matMul_sub_left matMul_sub_right matSub subst_matSub matSub_congr_matEq matSub_self)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algMul subst_algMul colOfMat subst_colOfMat colOfMat_at inRegAlg isCommRatAlg
   subst_isCommRatAlg isRatAlg isRatAlg_leftUnit matMul_stdCol regRep subst_regRep
   regRep_add regRep_algMul regRep_comm regRep_congr_matEq regRep_neg regRep_sub regRep_zero
   stdCol subst_stdCol)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: Column extraction, filter concatenation, subtraction, and powers
-- ============================================================================

section FilterHelpers

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Left column extraction from a horizontal concatenation. -/
theorem colOfMat_hcat_left (A₁ A₂ d m₁ m₂ : PTm n) {j : PTm n}
    (hj : Γ ⊢[PRAAx] lt j m₁) :
    Γ ⊢[PRAAx] matEq (colOfMat (hcatMat A₁ A₂ d m₁ m₂) j d) (colOfMat A₁ j d) d one := by
  unfold RationalMatrixAlgebra.matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hc] with [hj] using
    [subst_rationalEq, subst_cell, subst_colOfMat, subst_hcatMat, InductTactics.subst_one]
  ipra_scope [i, c] _ Δ shifting [A₁, A₂, d, m₁, m₂, j]
  have hc0 : Δ ⊢[PRAAx] c ≐ zero := Order.eq_zero_of_lt_one hc
  have e1 := (cell_congr (.eqRefl _) (.eqRefl i) hc0).eqTrans
    (colOfMat_at (hcatMat A₁' A₂' d' m₁' m₂') j' d' i hi)
  have e2 := hcatMat_left A₁' A₂' d' m₁' m₂' i j' hi hj
  have e3 := (colOfMat_at A₁' j' d' i hi).eqSymm.eqTrans
    (cell_congr (.eqRefl _) (.eqRefl i) hc0.eqSymm)
  exact rationalEq_of_eq (e1.eqTrans (e2.eqTrans e3))

/-- Right column extraction from a horizontal concatenation. -/
theorem colOfMat_hcat_right (A₁ A₂ d m₁ m₂ : PTm n) {j : PTm n}
    (hj : Γ ⊢[PRAAx] lt j m₂) :
    Γ ⊢[PRAAx] matEq (colOfMat (hcatMat A₁ A₂ d m₁ m₂) (m₁ + j) d) (colOfMat A₂ j d) d one := by
  unfold RationalMatrixAlgebra.matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hc] with [hj] using
    [subst_rationalEq, subst_cell, subst_colOfMat, subst_hcatMat, InductTactics.subst_one]
  ipra_scope [i, c] _ Δ shifting [A₁, A₂, d, m₁, m₂, j]
  have hc0 : Δ ⊢[PRAAx] c ≐ zero := Order.eq_zero_of_lt_one hc
  have hle : Δ ⊢[PRAAx] le m₁' (m₁' + j') := le_add_right m₁' j'
  have hlt : Δ ⊢[PRAAx] lt (m₁' + j') (m₁' + m₂') := by
    have hm := eq_add_of_le hj
    have heq : Δ ⊢[PRAAx] m₁' + m₂' ≐ succ (m₁' + j') + monus m₂' (succ j') :=
      (congrAdd (.eqRefl m₁') hm).eqTrans
        ((add_assoc m₁' (succ j') _).eqSymm.eqTrans
          (congrAdd (add_succ m₁' j') (.eqRefl _)))
    exact le_of_eq_add heq
  have hsub : Δ ⊢[PRAAx] monus (m₁' + j') m₁' ≐ j' := by
    have hm := eq_add_of_le hle
    ipra_lc -natEq hm
  have e1 := (cell_congr (.eqRefl _) (.eqRefl i) hc0).eqTrans
    (colOfMat_at (hcatMat A₁' A₂' d' m₁' m₂') (m₁' + j') d' i hi)
  have e2 := (hcatMat_right A₁' A₂' d' m₁' m₂' i (m₁' + j') hi hle hlt).eqTrans
    (cell_congr (.eqRefl A₂') (.eqRefl i) hsub)
  have e3 := (colOfMat_at A₂' j' d' i hi).eqSymm.eqTrans
    (cell_congr (.eqRefl _) (.eqRefl i) hc0.eqSymm)
  exact rationalEq_of_eq (e1.eqTrans (e2.eqTrans e3))

/-- Column extraction commutes with left matrix multiplication. -/
theorem colOfMat_matMul (M B d m : PTm n) {j : PTm n} (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] matEq (colOfMat (matMul M B d d m) j d)
      (matMul M (colOfMat B j d) d d one) d one :=
  ipra_chain matEq_trans [
    matEq_symm (matMul_stdCol (matMul M B d d m) d m j hj),
    matMul_assoc M B (stdCol m j) d d m one,
    matMul_congr_right M d d one (matMul_stdCol B d m j hj)]

/-- Column extraction commutes with matrix negation. -/
theorem colOfMat_matNeg (A d m : PTm n) {j : PTm n} (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] matEq (colOfMat (matNeg A d m) j d) (matNeg (colOfMat A j d) d one) d one := by
  unfold RationalMatrixAlgebra.matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hc] with [hj] using
    [subst_rationalEq, subst_cell, subst_colOfMat, subst_matNeg, InductTactics.subst_one]
  ipra_scope [i, c] _ Δ shifting [A, d, m, j]
  have hc0 : Δ ⊢[PRAAx] c ≐ zero := Order.eq_zero_of_lt_one hc
  have hz : Δ ⊢[PRAAx] lt (zero : PTm _) one := le_refl one
  have e1 := (cell_congr (.eqRefl _) (.eqRefl i) hc0).eqTrans
    (colOfMat_at (matNeg A' d' m') j' d' i hi)
  have e2 := matNeg_at A' d' m' i j' hi hj
  have e3 := RationalAlgebra.negative_congr (colOfMat_at A' j' d' i hi).eqSymm
  have e4 := (matNeg_at (colOfMat A' j' d') d' one i zero hi hz).eqSymm.eqTrans
    (cell_congr (.eqRefl _) (.eqRefl i) hc0.eqSymm)
  exact rationalEq_of_eq (e1.eqTrans (e2.eqTrans (e3.eqTrans e4)))

/-- Extracting column `0` of a `d × 1` column vector returns the vector itself. -/
theorem colOfMat_zero_self (X d : PTm n) :
    Γ ⊢[PRAAx] matEq (colOfMat X zero d) X d one := by
  unfold RationalMatrixAlgebra.matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hc] with [] using
    [subst_rationalEq, subst_cell, subst_colOfMat, InductTactics.subst_one]
  ipra_scope [i, c] _ Δ shifting [X, d]
  have hc0 : Δ ⊢[PRAAx] c ≐ zero := Order.eq_zero_of_lt_one hc
  exact rationalEq_of_eq ((cell_congr (.eqRefl _) (.eqRefl i) hc0).eqTrans
    ((colOfMat_at X' zero d' i hi).eqTrans (cell_congr (.eqRefl X') (.eqRefl i) hc0.eqSymm)))

/-- Evaluating a width-`1` filter `filtered E d A B P one` collapses `colOfMat _ zero d`. -/
theorem filtered_one (E d A B P : PTm n) :
    Γ ⊢[PRAAx] matEq (filtered E d A B P one)
      (matMul (regRep E d A) (matMul P (regRep E d B) d d d) d d d) d d :=
  ipra_chain matEq_trans [
    matEq_of_eq (filtered_succ E d A B P zero),
    matAdd_congr_matEq (matEq_of_eq (filtered_zero E d A B P)) (matEq_refl _ d d),
    matAdd_zero_left _ d d,
    matMul_congr_left _ d d d (regRep_congr_matEq (colOfMat_zero_self A d)),
    matMul_congr_right (regRep E d A) d d d
      (matMul_congr_right P d d d (regRep_congr_matEq (colOfMat_zero_self B d)))]

private theorem sandwich_congr_cols_local {E d A₁ A₂ B₁ B₂ P j₁ j₂ : PTm n}
    (hA : Γ ⊢[PRAAx] matEq (colOfMat A₁ j₁ d) (colOfMat A₂ j₂ d) d one)
    (hB : Γ ⊢[PRAAx] matEq (colOfMat B₁ j₁ d) (colOfMat B₂ j₂ d) d one) :
    Γ ⊢[PRAAx] matEq (sandwich E d A₁ B₁ P j₁) (sandwich E d A₂ B₂ P j₂) d d :=
  matEq_trans
    (matMul_congr_left (matMul P (regRep E d (colOfMat B₁ j₁ d)) d d d) d d d
      (regRep_congr_matEq hA))
    (matMul_congr_right (regRep E d (colOfMat A₂ j₂ d)) d d d
      (matMul_congr_right P d d d (regRep_congr_matEq hB)))

private theorem filtered_congr_len (E d A B P : PTm n) {a b : PTm n}
    (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] filtered E d A B P a ≐ filtered E d A B P b :=
  RewriteTactics.eqCongrPairs_of_eq (filtered (var 1) (var 2) (var 3) (var 4) (var 5) (var 0))
    ![⟨a, b, hab⟩, ⟨E, E, .eqRefl E⟩, ⟨d, d, .eqRefl d⟩, ⟨A, A, .eqRefl A⟩,
      ⟨B, B, .eqRefl B⟩, ⟨P, P, .eqRefl P⟩]
    (by simp only [subst_filtered, Syn.subst_var, Matrix.cons_val])
    (by simp only [subst_filtered, Syn.subst_var, Matrix.cons_val])

private theorem hcat_filtered_left (E d A₁ A₂ B₁ B₂ P m₁ m₂ : PTm n) (k : PTm n) :
    Γ ⊢[PRAAx] le k m₁ ⟶
      matEq (filtered E d (hcatMat A₁ A₂ d m₁ m₂) (hcatMat B₁ B₂ d m₁ m₂) P k)
        (filtered E d A₁ B₁ P k) d d := by
  ipra_binduct k using [subst_matEq, subst_filtered, subst_hcatMat]
  · ipra_enter [_h0]
    exact matEq_trans (matEq_of_eq (filtered_zero _ _ _ _ _))
      (matEq_symm (matEq_of_eq (filtered_zero _ _ _ _ _)))
  · ipra_step [ih] using [subst_matEq, subst_filtered, subst_hcatMat]
    ipra_enter [hsk] with [ih] using [subst_matEq, subst_filtered, subst_hcatMat]
    ipra_scope j sh Δ
    have hj : Δ ⊢[PRAAx] lt j (sh m₁) := hsk
    exact ipra_chain matEq_trans [
      matEq_of_eq (filtered_succ _ _ _ _ _ j),
      matAdd_congr_matEq (ih.impE (le_of_lt hj))
        (sandwich_congr_cols_local
          (colOfMat_hcat_left (sh A₁) (sh A₂) (sh d) (sh m₁) (sh m₂) hj)
          (colOfMat_hcat_left (sh B₁) (sh B₂) (sh d) (sh m₁) (sh m₂) hj)),
      matEq_symm (matEq_of_eq (filtered_succ _ _ _ _ _ j))]

private theorem hcat_filtered_full (E d A₁ A₂ B₁ B₂ P m₁ m₂ k : PTm n) :
    Γ ⊢[PRAAx] le k m₂ ⟶
      matEq (filtered E d (hcatMat A₁ A₂ d m₁ m₂) (hcatMat B₁ B₂ d m₁ m₂) P (m₁ + k))
        (matAdd (filtered E d A₁ B₁ P m₁) (filtered E d A₂ B₂ P k) d d) d d := by
  ipra_binduct k using [subst_matEq, subst_filtered, subst_hcatMat, subst_matAdd]
  · ipra_enter [_h0]
    exact ipra_chain matEq_trans [
      matEq_of_eq (filtered_congr_len _ _ _ _ _ (add_zero _)),
      (hcat_filtered_left E d A₁ A₂ B₁ B₂ P m₁ m₂ m₁).impE (le_refl m₁),
      matEq_symm (matAdd_zero_right _ d d),
      matAdd_congr_matEq (matEq_refl _ d d) (matEq_symm (matEq_of_eq (filtered_zero E d A₂ B₂ P)))]
  · ipra_step [ih] using [subst_matEq, subst_filtered, subst_hcatMat, subst_matAdd]
    ipra_enter [hsk] with [ih] using [subst_matEq, subst_filtered, subst_hcatMat, subst_matAdd]
    ipra_scope j sh Δ
    have hj : Δ ⊢[PRAAx] lt j (sh m₂) := hsk
    let A := hcatMat (sh A₁) (sh A₂) (sh d) (sh m₁) (sh m₂)
    let B := hcatMat (sh B₁) (sh B₂) (sh d) (sh m₁) (sh m₂)
    have hstep_rhs : Δ ⊢[PRAAx] matEq
        (sandwich (sh E) (sh d) A B (sh P) (sh m₁ + j))
        (sandwich (sh E) (sh d) (sh A₂) (sh B₂) (sh P) j) (sh d) (sh d) :=
      sandwich_congr_cols_local
        (colOfMat_hcat_right (sh A₁) (sh A₂) (sh d) (sh m₁) (sh m₂) hj)
        (colOfMat_hcat_right (sh B₁) (sh B₂) (sh d) (sh m₁) (sh m₂) hj)
    exact ipra_chain matEq_trans [
      matEq_of_eq (filtered_congr_len (sh E) (sh d) A B (sh P) (add_succ (sh m₁) j)),
      matEq_of_eq (filtered_succ (sh E) (sh d) A B (sh P) (sh m₁ + j)),
      matAdd_congr_matEq (ih.impE (le_of_lt hj)) hstep_rhs,
      matAdd_assoc (filtered (sh E) (sh d) (sh A₁) (sh B₁) (sh P) (sh m₁))
        (filtered (sh E) (sh d) (sh A₂) (sh B₂) (sh P) j)
        (sandwich (sh E) (sh d) (sh A₂) (sh B₂) (sh P) j) (sh d) (sh d),
      matAdd_congr_matEq (matEq_refl _ (sh d) (sh d))
        (matEq_symm (matEq_of_eq (filtered_succ (sh E) (sh d) (sh A₂) (sh B₂) (sh P) j)))]

/-- `filtered` splits additively across horizontal concatenation of coefficient matrices. -/
theorem filtered_hcat (E d A₁ A₂ B₁ B₂ P m₁ m₂ : PTm n) :
    Γ ⊢[PRAAx] matEq
      (filtered E d (hcatMat A₁ A₂ d m₁ m₂) (hcatMat B₁ B₂ d m₁ m₂) P (m₁ + m₂))
      (matAdd (filtered E d A₁ B₁ P m₁) (filtered E d A₂ B₂ P m₂) d d) d d :=
  (hcat_filtered_full E d A₁ A₂ B₁ B₂ P m₁ m₂ m₂).impE (le_refl m₂)

/-- `annihilates` is closed under horizontal concatenation of two annihilating filters. -/
theorem annihilates_hcat {E d A₁ A₂ B₁ B₂ S m₁ m₂ N : PTm n}
    (h₁ : Γ ⊢[PRAAx] annihilates E d A₁ B₁ S m₁ N)
    (h₂ : Γ ⊢[PRAAx] annihilates E d A₂ B₂ S m₂ N) :
    Γ ⊢[PRAAx] annihilates E d (hcatMat A₁ A₂ d m₁ m₂) (hcatMat B₁ B₂ d m₁ m₂) S (m₁ + m₂) N := by
  unfold annihilates
  ipra_enter [hi, hpos] with [h₁, h₂] using [subst_matEq, subst_filtered, subst_hcatMat,
    subst_power, subst_zeroMat, subst_annihilates, InductTactics.subst_one]
  ipra_scope i sh Δ
  exact ipra_chain matEq_trans [
    filtered_hcat (sh E) (sh d) (sh A₁) (sh A₂) (sh B₁) (sh B₂) (power (sh S) (sh d) i) (sh m₁) (sh m₂),
    matAdd_congr_matEq
      (RationalCyclicProduct.annihilates_at h₁ hi hpos)
      (RationalCyclicProduct.annihilates_at h₂ hi hpos),
    matAdd_zero_left _ (sh d) (sh d)]

/-- Linearity of `filtered` across subtraction. -/
theorem filtered_sub (E d A B P Q m : PTm n) :
    Γ ⊢[PRAAx] matEq (filtered E d A B (matSub P Q d d) m)
      (matSub (filtered E d A B P m) (filtered E d A B Q m) d d) d d := by
  ipra_binduct m using [subst_matEq, subst_filtered, subst_matSub]
  · exact ipra_chain matEq_trans [
      matEq_of_eq (filtered_zero E d A B (matSub P Q d d)),
      matEq_symm (matAdd_zero_right (zeroMat d d) d d),
      matAdd_congr_matEq (matEq_symm (matEq_of_eq (filtered_zero E d A B P)))
        (matEq_trans (matEq_symm (by ipra_mat_expr : Γ ⊢[PRAAx] matEq (matNeg (zeroMat d d) d d) (zeroMat d d) d d))
          (matNeg_congr_matEq (matEq_symm (matEq_of_eq (filtered_zero E d A B Q)))))]
  · ipra_step [ih] using [subst_matEq, subst_filtered, subst_matSub]
    ipra_scope j sh Δ
    let E' := sh E
    let d' := sh d
    let A' := sh A
    let B' := sh B
    let P' := sh P
    let Q' := sh Q
    have hsw : Δ ⊢[PRAAx] matEq (sandwich E' d' A' B' (matSub P' Q' d' d') j)
        (matSub (sandwich E' d' A' B' P' j) (sandwich E' d' A' B' Q' j) d' d') d' d' := by
      unfold sandwich
      ipra_mat_expr
    exact ipra_chain matEq_trans [
      matEq_of_eq (filtered_succ E' d' A' B' (matSub P' Q' d' d') j),
      matAdd_congr_matEq ih hsw,
      (by ipra_mat_expr : Δ ⊢[PRAAx] matEq
        (matAdd (matSub (filtered E' d' A' B' P' j) (filtered E' d' A' B' Q' j) d' d')
          (matSub (sandwich E' d' A' B' P' j) (sandwich E' d' A' B' Q' j) d' d') d' d')
        (matSub (matAdd (filtered E' d' A' B' P' j) (sandwich E' d' A' B' P' j) d' d')
          (matAdd (filtered E' d' A' B' Q' j) (sandwich E' d' A' B' Q' j) d' d') d' d') d' d'),
      matSub_congr_matEq
        (matEq_symm (matEq_of_eq (filtered_succ E' d' A' B' P' j)))
        (matEq_symm (matEq_of_eq (filtered_succ E' d' A' B' Q' j)))]

/-- Every power `power S d k` of a multiplicative action `S` also respects multiplication. -/
theorem respects_power {E e S d : PTm n} (k : PTm n)
    (comm : Γ ⊢[PRAAx] isCommRatAlg E e d) (act : Γ ⊢[PRAAx] respects E S d) :
    Γ ⊢[PRAAx] respects E (power S d k) d := by
  ipra_binduct k using [subst_respects, subst_power]
  · unfold respects
    ipra_enter [hj] with [] using [subst_matEq, subst_matMul, subst_regRep, subst_stdCol, subst_power]
    ipra_scope j sh Δ
    let E' := sh E
    let d' := sh d
    let v := stdCol d' j
    have hp0 : Δ ⊢[PRAAx] matEq (power (sh S) d' zero) (identityMat d') d' d' :=
      matEq_of_eq (power_zero (sh S) d')
    exact ipra_chain matEq_trans [
      matMul_congr_left (power (sh S) d' zero) d' d' d'
        (regRep_congr_matEq (matEq_trans (matMul_congr_left v d' d' one hp0) (matMul_id_left v d' one))),
      matMul_congr_right (regRep E' d' v) d' d' d' hp0,
      matMul_id_right (regRep E' d' v) d' d',
      matEq_symm (matMul_id_left (regRep E' d' v) d' d'),
      matMul_congr_left (regRep E' d' v) d' d' d' (matEq_symm hp0)]
  · ipra_step [ih] with [comm, act] using [subst_respects, subst_power, subst_isCommRatAlg]
    ipra_scope m sh Δ
    unfold respects
    ipra_enter [hj] with [comm, act, ih] using
      [subst_matEq, subst_matMul, subst_regRep, subst_stdCol, subst_power, subst_isCommRatAlg, subst_respects]
    ipra_scope j sh2 Δ2
    let E' := sh2 (sh E)
    let d' := sh2 (sh d)
    let S' := sh2 (sh S)
    let T' := power S' d' (sh2 m)
    let v := stdCol d' j
    have hp : Δ2 ⊢[PRAAx] matEq (power S' d' (succ (sh2 m))) (matMul S' T' d' d' d') d' d' :=
      matEq_of_eq (power_succ S' d' (sh2 m))
    have hSTv : Δ2 ⊢[PRAAx] matEq (matMul (power S' d' (succ (sh2 m))) v d' d' one)
        (matMul S' (matMul T' v d' d' one) d' d' one) d' one :=
      matEq_trans (matMul_congr_left v d' d' one hp) (matMul_assoc S' T' v d' d' d' one)
    exact ipra_chain matEq_trans [
      matMul_congr_left (power S' d' (succ (sh2 m))) d' d' d' (regRep_congr_matEq hSTv),
      matMul_congr_right (regRep E' d' (matMul S' (matMul T' v d' d' one) d' d' one)) d' d' d' hp,
      matEq_symm (matMul_assoc (regRep E' d' (matMul S' (matMul T' v d' d' one) d' d' one)) S' T' d' d' d' d'),
      matMul_congr_left T' d' d' d' (respects_matrix comm act (matMul T' v d' d' one)),
      matMul_assoc S' (regRep E' d' (matMul T' v d' d' one)) T' d' d' d' d',
      matMul_congr_right S' d' d' d' (respects_matrix comm ih v),
      matEq_symm (matMul_assoc S' T' (regRep E' d' v) d' d' d' d'),
      matMul_congr_left (regRep E' d' v) d' d' d' (matEq_symm hp)]

/-- Twisted commutator identity: `T [α] - [β] T ≈ [T α - β] T` for any multiplicative `T`. -/
theorem respects_shift_sub {E e T d : PTm n} (α β : PTm n)
    (comm : Γ ⊢[PRAAx] isCommRatAlg E e d) (hT : Γ ⊢[PRAAx] respects E T d) :
    Γ ⊢[PRAAx] matEq
      (matSub (matMul T (regRep E d α) d d d) (matMul (regRep E d β) T d d d) d d)
      (matMul (regRep E d (matSub (matMul T α d d one) β d one)) T d d d) d d :=
  ipra_chain matEq_trans [
    matSub_congr_matEq (matEq_symm (respects_matrix comm hT α)) (matEq_refl _ d d),
    matEq_symm (matMul_sub_left (regRep E d (matMul T α d d one)) (regRep E d β) T d d d),
    matMul_congr_left T d d d (matEq_symm (regRep_sub E d (matMul T α d d one) β))]

end FilterHelpers

-- ============================================================================
-- Section 2: Linear-factor twist and binary-doubling Lagrange filter
-- ============================================================================

section LagrangeFilter

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Left coefficient matrix after applying the linear factor `P ↦ P [α] - [β] P`. -/
def twistLeft (E d A β m : PTm n) : PTm n :=
  hcatMat A (matNeg (matMul (regRep E d β) A d d m) d m) d m m

/-- Right coefficient matrix after applying the linear factor `P ↦ P [α] - [β] P`. -/
def twistRight (E d B α m : PTm n) : PTm n :=
  hcatMat (matMul (regRep E d α) B d d m) B d m m

ipra_subst twistLeft [subst_hcatMat, subst_matNeg, subst_matMul, subst_regRep]
ipra_subst twistRight [subst_hcatMat, subst_matMul, subst_regRep]

private theorem twist_right_filtered_gen (E e d A B β P w k : PTm n)
    (comm : Γ ⊢[PRAAx] isCommRatAlg E e d) :
    Γ ⊢[PRAAx] le k w ⟶
      matEq (filtered E d (matNeg (matMul (regRep E d β) A d d w) d w) B P k)
        (matNeg (filtered E d A B (matMul (regRep E d β) P d d d) k) d d) d d := by
  ipra_binduct k using [subst_matEq, subst_filtered, subst_matNeg, subst_matMul, subst_regRep]
  · ipra_enter [_h0]
    exact ipra_chain matEq_trans [
      matEq_of_eq (filtered_zero _ _ _ _ _),
      matEq_symm (by ipra_mat_expr : _ ⊢[PRAAx] matEq (matNeg (zeroMat d d) d d) (zeroMat d d) d d),
      matNeg_congr_matEq (matEq_symm (matEq_of_eq (filtered_zero _ _ _ _ _)))]
  · ipra_step [ih] with [comm] using
      [subst_matEq, subst_filtered, subst_matNeg, subst_matMul, subst_regRep, subst_isCommRatAlg]
    ipra_enter [hsk] with [ih, comm] using
      [subst_matEq, subst_filtered, subst_matNeg, subst_matMul, subst_regRep, subst_isCommRatAlg]
    ipra_scope j sh Δ
    have hj : Δ ⊢[PRAAx] lt j (sh w) := hsk
    let E' := sh E
    let d' := sh d
    let A' := sh A
    let B' := sh B
    let β' := sh β
    let P' := sh P
    let w' := sh w
    have hneg_col := matEq_trans
      (colOfMat_matNeg (matMul (regRep E' d' β') A' d' d' w') d' w' hj)
      (matNeg_congr_matEq (colOfMat_matMul (regRep E' d' β') A' d' w' hj))
    have hreg_col : Δ ⊢[PRAAx] matEq
        (regRep E' d' (colOfMat (matNeg (matMul (regRep E' d' β') A' d' d' w') d' w') j d'))
        (matNeg (matMul (regRep E' d' (colOfMat A' j d')) (regRep E' d' β') d' d' d') d' d') d' d' :=
      ipra_chain matEq_trans [
        regRep_congr_matEq hneg_col,
        regRep_neg E' d' _,
        matNeg_congr_matEq (regRep_algMul E' (sh e) d' β' (colOfMat A' j d') comm.andE₁),
        matNeg_congr_matEq (regRep_comm E' (sh e) d' β' (colOfMat A' j d') comm)]
    have hsw : Δ ⊢[PRAAx] matEq
        (sandwich E' d' (matNeg (matMul (regRep E' d' β') A' d' d' w') d' w') B' P' j)
        (matNeg (sandwich E' d' A' B' (matMul (regRep E' d' β') P' d' d' d') j) d' d') d' d' := by
      unfold sandwich
      let X := regRep E' d' (colOfMat A' j d')
      let Y := regRep E' d' (colOfMat B' j d')
      let Rβ := regRep E' d' β'
      exact ipra_chain matEq_trans [
        matMul_congr_left (matMul P' Y d' d' d') d' d' d' hreg_col,
        matMul_neg_left (matMul X Rβ d' d' d') (matMul P' Y d' d' d') d' d' d',
        matNeg_congr_matEq (ipra_chain matEq_trans [
          matMul_assoc X Rβ (matMul P' Y d' d' d') d' d' d' d',
          matMul_congr_right X d' d' d' (matEq_symm (matMul_assoc Rβ P' Y d' d' d' d'))])]
    exact ipra_chain matEq_trans [
      matEq_of_eq (filtered_succ E' d' _ B' P' j),
      matAdd_congr_matEq (ih.impE (le_of_lt hj)) hsw,
      matEq_symm (by ipra_mat_expr : Δ ⊢[PRAAx] matEq
        (matNeg (matAdd (filtered E' d' A' B' (matMul (regRep E' d' β') P' d' d' d') j)
          (sandwich E' d' A' B' (matMul (regRep E' d' β') P' d' d' d') j) d' d') d' d')
        (matAdd (matNeg (filtered E' d' A' B' (matMul (regRep E' d' β') P' d' d' d') j) d' d')
          (matNeg (sandwich E' d' A' B' (matMul (regRep E' d' β') P' d' d' d') j) d' d') d' d') d' d'),
      matNeg_congr_matEq (matEq_symm (matEq_of_eq (filtered_succ E' d' A' B' (matMul (regRep E' d' β') P' d' d' d') j)))]

private theorem twist_left_filtered_gen (E e d A B α P w k : PTm n)
    (comm : Γ ⊢[PRAAx] isCommRatAlg E e d) :
    Γ ⊢[PRAAx] le k w ⟶
      matEq (filtered E d A (matMul (regRep E d α) B d d w) P k)
        (filtered E d A B (matMul P (regRep E d α) d d d) k) d d := by
  ipra_binduct k using [subst_matEq, subst_filtered, subst_matMul, subst_regRep]
  · ipra_enter [_h0]
    exact matEq_trans (matEq_of_eq (filtered_zero _ _ _ _ _))
      (matEq_symm (matEq_of_eq (filtered_zero _ _ _ _ _)))
  · ipra_step [ih] with [comm] using
      [subst_matEq, subst_filtered, subst_matMul, subst_regRep, subst_isCommRatAlg]
    ipra_enter [hsk] with [ih, comm] using
      [subst_matEq, subst_filtered, subst_matMul, subst_regRep, subst_isCommRatAlg]
    ipra_scope j sh Δ
    have hj : Δ ⊢[PRAAx] lt j (sh w) := hsk
    let E' := sh E
    let d' := sh d
    let A' := sh A
    let B' := sh B
    let α' := sh α
    let P' := sh P
    let w' := sh w
    have hsw : Δ ⊢[PRAAx] matEq
        (sandwich E' d' A' (matMul (regRep E' d' α') B' d' d' w') P' j)
        (sandwich E' d' A' B' (matMul P' (regRep E' d' α') d' d' d') j) d' d' := by
      unfold sandwich
      let X := regRep E' d' (colOfMat A' j d')
      let Y := regRep E' d' (colOfMat B' j d')
      let Rα := regRep E' d' α'
      exact matMul_congr_right X d' d' d' (ipra_chain matEq_trans [
        matMul_congr_right P' d' d' d' (matEq_trans
          (regRep_congr_matEq (colOfMat_matMul Rα B' d' w' hj))
          (regRep_algMul E' (sh e) d' α' (colOfMat B' j d') comm.andE₁)),
        matEq_symm (matMul_assoc P' Rα Y d' d' d' d')])
    exact ipra_chain matEq_trans [
      matEq_of_eq (filtered_succ E' d' A' _ P' j),
      matAdd_congr_matEq (ih.impE (le_of_lt hj)) hsw,
      matEq_symm (matEq_of_eq (filtered_succ E' d' A' B' (matMul P' (regRep E' d' α') d' d' d') j))]

/-- Evaluating a linear-factor twisted filter gives `F(P [α] - [β] P)`. -/
theorem twistFilter_eval {E e d A B α β P m : PTm n}
    (comm : Γ ⊢[PRAAx] isCommRatAlg E e d) :
    Γ ⊢[PRAAx] matEq
      (filtered E d (twistLeft E d A β m) (twistRight E d B α m) P (m + m))
      (filtered E d A B (matSub (matMul P (regRep E d α) d d d)
        (matMul (regRep E d β) P d d d) d d) m) d d :=
  ipra_chain matEq_trans [
    (hcat_filtered_full E d A (matNeg (matMul (regRep E d β) A d d m) d m)
      (matMul (regRep E d α) B d d m) B P m m m).impE (le_refl m),
    matAdd_congr_matEq
      ((twist_left_filtered_gen E e d A B α P m m comm).impE (le_refl m))
      ((twist_right_filtered_gen E e d A B β P m m comm).impE (le_refl m)),
    matEq_symm (filtered_sub E d A B (matMul P (regRep E d α) d d d)
      (matMul (regRep E d β) P d d d) m)]

private def lagrangeStart : PTm 1 :=
  let z := sndT (var 0)
  let e := fstT (sndT z)
  let γ := sndT (sndT (sndT z))
  pairT γ e

private def lagrangeNext : PTm 3 :=
  let p := var 2
  let k := var 0
  let st := var 1
  let E := fstT (fstT p)
  let d := sndT (fstT p)
  let z := sndT p
  let S := fstT z
  let α := fstT (sndT (sndT z))
  let m := pw two k
  let β := matMul (power S d (succ k)) α d d one
  pairT (twistLeft E d (fstT st) β m) (twistRight E d (sndT st) α m)

/-- Packed `(A, B)` state of the `k`-step Lagrange filter (`pw two k` columns each). -/
def lagrangeState (E e S d α γ k : PTm n) : PTm n :=
  ap2 (rec2 lagrangeStart lagrangeNext) k (pairT (pairT E d) (pairT S (pairT e (pairT α γ))))

/-- Left `d × pw two k` coefficient matrix of the `k`-step Lagrange filter. -/
def lagrangeLeft (E e S d α γ k : PTm n) : PTm n := fstT (lagrangeState E e S d α γ k)

/-- Right `d × pw two k` coefficient matrix of the `k`-step Lagrange filter. -/
def lagrangeRight (E e S d α γ k : PTm n) : PTm n := sndT (lagrangeState E e S d α γ k)

private def prodStart : PTm 1 := fstT (sndT (sndT (var 0)))

private def prodNext : PTm 3 :=
  let p := var 2
  let k := var 0
  let acc := var 1
  let E := fstT (fstT p)
  let d := sndT (fstT p)
  let S := fstT (sndT p)
  let α := sndT (sndT (sndT p))
  algMul E d acc (matSub α (matMul (power S d (succ k)) α d d one) d one)

/-- The `k`-step Lagrange product `∏_{j=1}^k (α - S^j α)` in algebra coordinates. -/
def lagrangeProd (E e S d α k : PTm n) : PTm n :=
  ap2 (rec2 prodStart prodNext) k (pairT (pairT E d) (pairT S (pairT e α)))

ipra_subst lagrangeState
ipra_subst lagrangeLeft [subst_fstT, subst_lagrangeState]
ipra_subst lagrangeRight [subst_sndT, subst_lagrangeState]
ipra_subst lagrangeProd

theorem lagrangeState_zero (E e S d α γ : PTm n) :
    Γ ⊢[PRAAx] lagrangeState E e S d α γ zero ≐ pairT γ e := by
  have h0 := rec2_zero (Γ := Γ) lagrangeStart lagrangeNext
    (pairT (pairT E d) (pairT S (pairT e (pairT α γ))))
  refine h0.eqTrans ?_
  simp only [lagrangeStart, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  ipra_pair_simp

theorem lagrangeState_succ (E e S d α γ k : PTm n) :
    Γ ⊢[PRAAx] lagrangeState E e S d α γ (succ k) ≐
      let m := pw two k
      let β := matMul (power S d (succ k)) α d d one
      pairT (twistLeft E d (lagrangeLeft E e S d α γ k) β m)
        (twistRight E d (lagrangeRight E e S d α γ k) α m) := by
  dsimp only [lagrangeLeft, lagrangeRight]
  let y := pairT (pairT E d) (pairT S (pairT e (pairT α γ)))
  have hs := rec2_succ (Γ := Γ) lagrangeStart lagrangeNext k y
  refine hs.eqTrans ?_
  set_option linter.unusedSimpArgs false in
  simp only [lagrangeNext, subst_pairT, subst_twistLeft, subst_twistRight, subst_matMul,
    subst_power, subst_fstT, subst_sndT, PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, pw, subst_ap2, InductTactics.subst_one, InductTactics.subst_two,
    Matrix.cons_val, y]
  ipra_pair_simp using [subst_pairT, subst_twistLeft, subst_twistRight, subst_matMul,
    subst_power, subst_fstT, subst_sndT]

theorem lagrangeProd_zero (E e S d α : PTm n) :
    Γ ⊢[PRAAx] lagrangeProd E e S d α zero ≐ e := by
  have h0 := rec2_zero (Γ := Γ) prodStart prodNext (pairT (pairT E d) (pairT S (pairT e α)))
  refine h0.eqTrans ?_
  simp only [prodStart, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  ipra_pair_simp

theorem lagrangeProd_succ (E e S d α k : PTm n) :
    Γ ⊢[PRAAx] lagrangeProd E e S d α (succ k) ≐
      algMul E d (lagrangeProd E e S d α k)
        (matSub α (matMul (power S d (succ k)) α d d one) d one) := by
  let y := pairT (pairT E d) (pairT S (pairT e α))
  have hs := rec2_succ (Γ := Γ) prodStart prodNext k y
  refine hs.eqTrans ?_
  set_option linter.unusedSimpArgs false in
  simp only [prodNext, subst_algMul, subst_matSub, subst_matMul, subst_power,
    subst_fstT, subst_sndT, PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, InductTactics.subst_one, Matrix.cons_val, y]
  ipra_pair_simp using [subst_algMul, subst_matSub, subst_matMul, subst_power]

attribute [irreducible] lagrangeStart lagrangeNext prodStart prodNext

theorem lagrangeLeft_zero (E e S d α γ : PTm n) :
    Γ ⊢[PRAAx] lagrangeLeft E e S d α γ zero ≐ γ :=
  (congrFst (lagrangeState_zero E e S d α γ)).eqTrans (fst_pair γ e)

theorem lagrangeRight_zero (E e S d α γ : PTm n) :
    Γ ⊢[PRAAx] lagrangeRight E e S d α γ zero ≐ e :=
  (congrSnd (lagrangeState_zero E e S d α γ)).eqTrans (snd_pair γ e)

theorem lagrangeLeft_succ (E e S d α γ k : PTm n) :
    Γ ⊢[PRAAx] lagrangeLeft E e S d α γ (succ k) ≐
      twistLeft E d (lagrangeLeft E e S d α γ k)
        (matMul (power S d (succ k)) α d d one) (pw two k) :=
  (congrFst (lagrangeState_succ E e S d α γ k)).eqTrans (fst_pair _ _)

theorem lagrangeRight_succ (E e S d α γ k : PTm n) :
    Γ ⊢[PRAAx] lagrangeRight E e S d α γ (succ k) ≐
      twistRight E d (lagrangeRight E e S d α γ k) α (pw two k) :=
  (congrSnd (lagrangeState_succ E e S d α γ k)).eqTrans (snd_pair _ _)

attribute [irreducible] lagrangeState lagrangeLeft lagrangeRight lagrangeProd

private theorem integerRect_congr {A A' r r' c c' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hr : Γ ⊢[PRAAx] r ≐ r') (hc : Γ ⊢[PRAAx] c ≐ c')
    (h : Γ ⊢[PRAAx] integerRect A' r' c') :
    Γ ⊢[PRAAx] integerRect A r c :=
  eqSubstPairs_of_eq (integerRect (var 0) (var 1) (var 2))
    ![⟨A', A, hA.eqSymm⟩, ⟨r', r, hr.eqSymm⟩, ⟨c', c, hc.eqSymm⟩]
    (by simp only [subst_integerRect, Syn.subst_var, Matrix.cons_val])
    (by simp only [subst_integerRect, Syn.subst_var, Matrix.cons_val]) h

private theorem pw_two_succ_add (k : PTm n) : Γ ⊢[PRAAx] pw two (succ k) ≐ pw two k + pw two k := by
  have h1 := pw_succ (Γ := Γ) two k
  have h2 : Γ ⊢[PRAAx] pw two k * two ≐ pw two k + pw two k := by ipra_ring
  exact h1.eqTrans h2

/-- `lagrangeProd` is integral when `E`, `S`, `e`, and `α` are integral. -/
theorem lagrangeProd_integer {E e S d α : PTm n} (k : PTm n)
    (iE : Γ ⊢[PRAAx] integerBasis E d)
    (ie : Γ ⊢[PRAAx] integerRect e d one)
    (iS : Γ ⊢[PRAAx] integerRect S d d)
    (iα : Γ ⊢[PRAAx] integerRect α d one) :
    Γ ⊢[PRAAx] integerRect (lagrangeProd E e S d α k) d one := by
  ipra_binduct k using [subst_integerRect, subst_lagrangeProd]
  · exact integerRect_congr (lagrangeProd_zero E e S d α) (.eqRefl d) (.eqRefl one) ie
  · ipra_step [ih] with [iE, iS, iα] using [subst_integerRect, subst_lagrangeProd, subst_integerBasis]
    ipra_scope j sh Δ
    have iδ : Δ ⊢[PRAAx] integerRect
        (matSub (sh α) (matMul (power (sh S) (sh d) (succ j)) (sh α) (sh d) (sh d) one) (sh d) one)
        (sh d) one :=
      integer_add iα (integer_neg (integer_mul (integer_power (succ j) iS) iα))
    exact integerRect_congr
      (lagrangeProd_succ (sh E) (sh e) (sh S) (sh d) (sh α) j)
      (.eqRefl (sh d)) (.eqRefl one) (integer_product iE ih iδ)

/-- `lagrangeLeft` is integral of shape `d × pw two k`. -/
theorem lagrangeLeft_integer {E e S d α γ : PTm n} (k : PTm n)
    (iE : Γ ⊢[PRAAx] integerBasis E d)
    (iS : Γ ⊢[PRAAx] integerRect S d d)
    (iα : Γ ⊢[PRAAx] integerRect α d one)
    (iγ : Γ ⊢[PRAAx] integerRect γ d one) :
    Γ ⊢[PRAAx] integerRect (lagrangeLeft E e S d α γ k) d (pw two k) := by
  ipra_binduct k using [subst_integerRect, subst_lagrangeLeft, pw]
  · exact integerRect_congr (lagrangeLeft_zero E e S d α γ) (.eqRefl d) (pw_zero two) iγ
  · ipra_step [ih] with [iE, iS, iα] using [subst_integerRect, subst_lagrangeLeft, pw, subst_integerBasis]
    ipra_scope j sh Δ
    have iβ := integer_mul (integer_power (succ j) iS) iα
    exact integerRect_congr
      (lagrangeLeft_succ (sh E) (sh e) (sh S) (sh d) (sh α) (sh γ) j)
      (.eqRefl (sh d)) (pw_two_succ_add j)
      (integer_hcat ih (integer_neg (integer_mul (integer_regular iE iβ) ih)))

/-- `lagrangeRight` is integral of shape `d × pw two k`. -/
theorem lagrangeRight_integer {E e S d α γ : PTm n} (k : PTm n)
    (iE : Γ ⊢[PRAAx] integerBasis E d)
    (ie : Γ ⊢[PRAAx] integerRect e d one)
    (iα : Γ ⊢[PRAAx] integerRect α d one) :
    Γ ⊢[PRAAx] integerRect (lagrangeRight E e S d α γ k) d (pw two k) := by
  ipra_binduct k using [subst_integerRect, subst_lagrangeRight, pw]
  · exact integerRect_congr (lagrangeRight_zero E e S d α γ) (.eqRefl d) (pw_zero two) ie
  · ipra_step [ih] with [iE, iα] using [subst_integerRect, subst_lagrangeRight, pw, subst_integerBasis]
    ipra_scope j sh Δ
    exact integerRect_congr
      (lagrangeRight_succ (sh E) (sh e) (sh S) (sh d) (sh α) (sh γ) j)
      (.eqRefl (sh d)) (pw_two_succ_add j)
      (integer_hcat (integer_mul (integer_regular iE iα) ih) ih)

/-- Evaluating the `k`-step Lagrange filter at `I_d` yields `[γ · ∏_{j=1}^k (α - S^j α)]`. -/
theorem lagrangeFilter_identity {E e S d α γ : PTm n} (k : PTm n)
    (comm : Γ ⊢[PRAAx] isCommRatAlg E e d) :
    Γ ⊢[PRAAx] matEq
      (filtered E d (lagrangeLeft E e S d α γ k) (lagrangeRight E e S d α γ k)
        (identityMat d) (pw two k))
      (regRep E d (algMul E d γ (lagrangeProd E e S d α k))) d d := by
  ipra_binduct k using [subst_matEq, subst_filtered, subst_lagrangeLeft, subst_lagrangeRight,
    subst_identityMat, subst_regRep, subst_algMul, subst_lagrangeProd, pw]
  · have hlen0 : Γ ⊢[PRAAx]
        filtered E d (lagrangeLeft E e S d α γ zero) (lagrangeRight E e S d α γ zero)
          (identityMat d) (pw two zero) ≐
        filtered E d γ e (identityMat d) one :=
      RewriteTactics.eqCongrPairs_of_eq
        (filtered (var 0) (var 1) (var 2) (var 3) (var 4) (var 5))
        ![⟨E, E, .eqRefl _⟩, ⟨d, d, .eqRefl _⟩,
          ⟨_, _, lagrangeLeft_zero E e S d α γ⟩,
          ⟨_, _, lagrangeRight_zero E e S d α γ⟩,
          ⟨identityMat d, identityMat d, .eqRefl _⟩,
          ⟨pw two zero, one, pw_zero two⟩]
        (by simp only [subst_filtered, Syn.subst_var, Matrix.cons_val])
        (by simp only [subst_filtered, Syn.subst_var, Matrix.cons_val])
    have hunit : Γ ⊢[PRAAx] matEq (algMul E d γ (lagrangeProd E e S d α zero)) γ d one :=
      ipra_chain matEq_trans [
        matMul_congr_right (regRep E d γ) d d one (matEq_of_eq (lagrangeProd_zero E e S d α)),
        RationalCoupled.algMul_comm comm γ e,
        matMul_congr_left γ d d one (isRatAlg_leftUnit comm.andE₁),
        matMul_id_left γ d one]
    exact ipra_chain matEq_trans [
      matEq_of_eq hlen0,
      filtered_one E d γ e (identityMat d),
      matMul_congr_right (regRep E d γ) d d d (matEq_trans
        (matMul_id_left (regRep E d e) d d) (isRatAlg_leftUnit comm.andE₁)),
      matMul_id_right (regRep E d γ) d d,
      matEq_symm (regRep_congr_matEq hunit)]
  · ipra_step [ih] with [comm] using [subst_matEq, subst_filtered, subst_lagrangeLeft,
      subst_lagrangeRight, subst_identityMat, subst_regRep, subst_algMul, subst_lagrangeProd,
      pw, subst_isCommRatAlg]
    ipra_scope j sh Δ
    let E' := sh E
    let e' := sh e
    let d' := sh d
    let S' := sh S
    let α' := sh α
    let γ' := sh γ
    let m := pw two j
    let A := lagrangeLeft E' e' S' d' α' γ' j
    let B := lagrangeRight E' e' S' d' α' γ' j
    let β := matMul (power S' d' (succ j)) α' d' d' one
    let δ := matSub α' β d' one
    let L := lagrangeProd E' e' S' d' α' j
    have hA_eq := lagrangeLeft_succ (Γ := Δ) E' e' S' d' α' γ' j
    have hB_eq := lagrangeRight_succ (Γ := Δ) E' e' S' d' α' γ' j
    have hP_eq := lagrangeProd_succ (Γ := Δ) E' e' S' d' α' j
    have hlen : Δ ⊢[PRAAx]
        filtered E' d' (lagrangeLeft E' e' S' d' α' γ' (succ j))
          (lagrangeRight E' e' S' d' α' γ' (succ j)) (identityMat d') (pw two (succ j)) ≐
        filtered E' d' (twistLeft E' d' A β m) (twistRight E' d' B α' m) (identityMat d') (m + m) :=
      RewriteTactics.eqCongrPairs_of_eq
        (filtered (var 0) (var 1) (var 2) (var 3) (var 4) (var 5))
        ![⟨E', E', .eqRefl _⟩, ⟨d', d', .eqRefl _⟩,
          ⟨_, _, hA_eq⟩, ⟨_, _, hB_eq⟩,
          ⟨identityMat d', identityMat d', .eqRefl _⟩,
          ⟨_, _, pw_two_succ_add j⟩]
        (by simp only [subst_filtered, Syn.subst_var, Matrix.cons_val])
        (by simp only [subst_filtered, Syn.subst_var, Matrix.cons_val]; rfl)
    have hid_sub : Δ ⊢[PRAAx] matEq
        (matSub (matMul (identityMat d') (regRep E' d' α') d' d' d')
          (matMul (regRep E' d' β) (identityMat d') d' d' d') d' d')
        (matMul (regRep E' d' δ) (identityMat d') d' d' d') d' d' :=
      ipra_chain matEq_trans [
        matSub_congr_matEq (matMul_id_left _ d' d') (matMul_id_right _ d' d'),
        matEq_symm (regRep_sub E' d' α' β),
        matEq_symm (matMul_id_right (regRep E' d' δ) d' d')]
    have hmul_assoc : Δ ⊢[PRAAx] matEq
        (algMul E' d' δ (algMul E' d' γ' L))
        (algMul E' d' γ' (algMul E' d' L δ)) d' one :=
      ipra_chain matEq_trans [
        RationalCoupled.algMul_comm comm δ (algMul E' d' γ' L),
        matMul_congr_left δ d' d' one (regRep_algMul E' e' d' γ' L comm.andE₁),
        matMul_assoc (regRep E' d' γ') (regRep E' d' L) δ d' d' d' one]
    exact ipra_chain matEq_trans [
      matEq_of_eq hlen,
      twistFilter_eval comm,
      filtered_congr E' A B m hid_sub,
      filtered_regular A B (identityMat d') m δ comm,
      matMul_congr_right (regRep E' d' δ) d' d' d' ih,
      matEq_symm (regRep_algMul E' e' d' δ (algMul E' d' γ' L) comm.andE₁),
      regRep_congr_matEq hmul_assoc,
      regRep_congr_matEq (matMul_congr_right (regRep E' d' γ') d' d' one (matEq_symm (matEq_of_eq hP_eq)))]

/-- The `k`-step Lagrange filter annihilates `power S d i` for every `1 ≤ i ≤ k`. -/
theorem lagrangeFilter_kill_le {E e S d α γ : PTm n} (k i : PTm n)
    (comm : Γ ⊢[PRAAx] isCommRatAlg E e d) (act : Γ ⊢[PRAAx] respects E S d) :
    Γ ⊢[PRAAx] le one i ⟶ le i k ⟶
      matEq (filtered E d (lagrangeLeft E e S d α γ k) (lagrangeRight E e S d α γ k)
        (power S d i) (pw two k)) (zeroMat d d) d d := by
  ipra_binduct k using [subst_matEq, subst_filtered, subst_lagrangeLeft, subst_lagrangeRight,
    subst_power, subst_zeroMat, pw]
  · ipra_enter [hi1, hi0]
    exact lt_zero_absurd _ (lt_of_lt_of_le hi1 hi0)
  · ipra_step [ih] with [comm, act] using [subst_matEq, subst_filtered, subst_lagrangeLeft,
      subst_lagrangeRight, subst_power, subst_zeroMat, pw, subst_isCommRatAlg, subst_respects]
    ipra_enter [hi1, hik] with [ih, comm, act] using [subst_matEq, subst_filtered,
      subst_lagrangeLeft, subst_lagrangeRight, subst_power, subst_zeroMat, pw,
      subst_isCommRatAlg, subst_respects]
    ipra_scope j sh Δ
    let E' := sh E
    let e' := sh e
    let d' := sh d
    let S' := sh S
    let α' := sh α
    let γ' := sh γ
    let i' := sh i
    let m := pw two j
    let A := lagrangeLeft E' e' S' d' α' γ' j
    let B := lagrangeRight E' e' S' d' α' γ' j
    let β := matMul (power S' d' (succ j)) α' d' d' one
    let T := power S' d' i'
    have hT : Δ ⊢[PRAAx] respects E' T d' := respects_power i' comm act
    have hlen : Δ ⊢[PRAAx]
        filtered E' d' (lagrangeLeft E' e' S' d' α' γ' (succ j))
          (lagrangeRight E' e' S' d' α' γ' (succ j)) T (pw two (succ j)) ≐
        filtered E' d' (twistLeft E' d' A β m) (twistRight E' d' B α' m) T (m + m) :=
      RewriteTactics.eqCongrPairs_of_eq
        (filtered (var 0) (var 1) (var 2) (var 3) (var 4) (var 5))
        ![⟨E', E', .eqRefl _⟩, ⟨d', d', .eqRefl _⟩,
          ⟨_, _, lagrangeLeft_succ E' e' S' d' α' γ' j⟩,
          ⟨_, _, lagrangeRight_succ E' e' S' d' α' γ' j⟩,
          ⟨T, T, .eqRefl _⟩,
          ⟨_, _, pw_two_succ_add j⟩]
        (by simp only [subst_filtered, Syn.subst_var, Matrix.cons_val])
        (by simp only [subst_filtered, Syn.subst_var, Matrix.cons_val]; rfl)
    have hbase := ipra_chain matEq_trans [
      matEq_of_eq hlen,
      twistFilter_eval comm,
      filtered_congr E' A B m (respects_shift_sub α' β comm hT),
      filtered_regular A B T m (matSub (matMul T α' d' d' one) β d' one) comm]
    have hcases : Δ ⊢[PRAAx] lt i' (succ j) ⋎ i' ≐ succ j :=
      lt_succ_cases (Common.lt_succ_of_le hik)
    ipra_cases hcases as [hlt, heq] with [ih, hi1, hbase]
    · have hzero := (ih.impE hi1).impE (Common.le_of_lt_succ hlt)
      exact ipra_chain matEq_trans [
        hbase,
        matMul_congr_right _ _ _ _ hzero,
        matMul_zero_right _ _ _ _]
    · have hpeq : _ :=
        (RewriteTactics.eqCongrPairs_of_eq (lhs := T) (rhs := power S' d' (succ j))
          (power (var 1) (var 2) (var 0))
          ![⟨i', succ j, heq⟩, ⟨S', S', .eqRefl _⟩, ⟨d', d', .eqRefl _⟩]
          (by simp only [subst_power, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]; rfl)
          (by simp only [subst_power, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]))
      have hdiff := ipra_chain matEq_trans [
        matSub_congr_matEq (matMul_congr_left α' d' d' one (matEq_of_eq hpeq))
          (matEq_refl β d' one),
        matSub_self β d' one]
      exact ipra_chain matEq_trans [
        hbase,
        matMul_congr_left _ _ _ _ (matEq_trans (regRep_congr_matEq hdiff) (regRep_zero E' d')),
        matMul_zero_left _ _ _ _]

/-- `annihilates` form of the `(pred N)`-step Lagrange filter for any `N ≥ 1`. -/
theorem lagrangeFilter_annihilates {E e S d α γ N : PTm n}
    (hN : Γ ⊢[PRAAx] le one N)
    (comm : Γ ⊢[PRAAx] isCommRatAlg E e d) (act : Γ ⊢[PRAAx] respects E S d) :
    Γ ⊢[PRAAx] annihilates E d
      (lagrangeLeft E e S d α γ (pred N)) (lagrangeRight E e S d α γ (pred N))
      S (pw two (pred N)) N := by
  unfold annihilates
  ipra_enter [hi, hpos] with [hN, comm, act] using [subst_matEq, subst_filtered,
    subst_lagrangeLeft, subst_lagrangeRight, subst_power, subst_zeroMat, pw,
    subst_isCommRatAlg, subst_respects]
  ipra_scope i sh Δ
  have hle : Δ ⊢[PRAAx] le i (pred (sh N)) :=
    Common.le_of_lt_succ (lt_congr (.eqRefl i) (Common.pos_of_one_le hN) hi)
  exact ((lagrangeFilter_kill_le (pred (sh N)) i comm act).impE hpos).impE hle

end LagrangeFilter

-- ============================================================================
-- Section 3: Public `Separates` constructors, `embedOver` transport, Bézout
-- ============================================================================

section PublicSeparates

/-- Trivial degree-1 `Separates` filter using `(e, e)` of width `1`. -/
theorem cyclic_separates_one {M : PRAModel} {x : M.V} {E e d D S : PTm 1}
    (ord : orderData E e d D ∈ theory M x) :
    Separates M x E S d one e e one := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ipra_fact [ord] => ord.andE₂.andE₂.andE₁
  · exact ipra_fact [ord] => ord.andE₂.andE₂.andE₁
  · ipra_derive [ord]
    have hAlg := ord.andE₁.andE₁.andE₁
    exact ipra_chain matEq_trans [
      filtered_one E d e e (identityMat d),
      matMul_congr_left _ d d d (isRatAlg_leftUnit hAlg),
      matMul_id_left _ d d,
      matMul_congr_right (identityMat d) d d d (isRatAlg_leftUnit hAlg),
      matMul_id_right (identityMat d) d d]
  · ipra_derive []
    unfold annihilates
    ipra_enter [hi, hpos] using [subst_matEq, subst_filtered, subst_power, subst_zeroMat, InductTactics.subst_one]
    exact lt_zero_absurd _ (lt_of_lt_of_le hpos (Common.le_of_lt_succ hi))

/-- Degree-`N` `Separates` witness from a single Lagrange pair `(α, γ)` satisfying
`γ · ∏_{j=1}^{N-1} (α - S^j α) ≈ e`. -/
theorem cyclic_separates_of_one_lagrange {M : PRAModel} {x : M.V}
    {E e d D S N α γ : PTm 1}
    (hN : le one N ∈ theory M x)
    (ord : orderData E e d D ∈ theory M x)
    (iS : integerRect S d d ∈ theory M x)
    (act : respects E S d ∈ theory M x)
    (iα : integerRect α d one ∈ theory M x)
    (iγ : integerRect γ d one ∈ theory M x)
    (hunit : matEq (algMul E d γ (lagrangeProd E e S d α (pred N))) e d one ∈ theory M x) :
    Separates M x E S d N
      (lagrangeLeft E e S d α γ (pred N))
      (lagrangeRight E e S d α γ (pred N))
      (pw two (pred N)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ipra_fact [ord, iS, iα, iγ] =>
      lagrangeLeft_integer (pred N) ord.andE₂.andE₁ iS iα iγ
  · exact ipra_fact [ord, iα] =>
      lagrangeRight_integer (pred N) ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ iα
  · exact ipra_fact [ord, hunit] =>
      ipra_chain matEq_trans [
        lagrangeFilter_identity (pred N) ord.andE₁.andE₁,
        regRep_congr_matEq hunit,
        isRatAlg_leftUnit ord.andE₁.andE₁.andE₁]
  · exact ipra_fact [hN, ord, act] =>
      lagrangeFilter_annihilates hN ord.andE₁.andE₁ act

/-- Degree-`N` `Separates` witness from two Lagrange pairs `(α₁, γ₁), (α₂, γ₂)` whose
combined Lagrange product equals `e`. Generalizes `involutive_separates_of_skew_combination`. -/
theorem cyclic_separates_of_two_lagrange {M : PRAModel} {x : M.V}
    {E e d D S N α₁ α₂ γ₁ γ₂ : PTm 1}
    (hN : le one N ∈ theory M x)
    (ord : orderData E e d D ∈ theory M x)
    (iS : integerRect S d d ∈ theory M x)
    (act : respects E S d ∈ theory M x)
    (iα₁ : integerRect α₁ d one ∈ theory M x)
    (iα₂ : integerRect α₂ d one ∈ theory M x)
    (iγ₁ : integerRect γ₁ d one ∈ theory M x)
    (iγ₂ : integerRect γ₂ d one ∈ theory M x)
    (hcomb : matEq
      (matAdd (algMul E d γ₁ (lagrangeProd E e S d α₁ (pred N)))
        (algMul E d γ₂ (lagrangeProd E e S d α₂ (pred N))) d one) e d one ∈ theory M x) :
    let m := pw two (pred N)
    let A₁ := lagrangeLeft E e S d α₁ γ₁ (pred N)
    let A₂ := lagrangeLeft E e S d α₂ γ₂ (pred N)
    let B₁ := lagrangeRight E e S d α₁ γ₁ (pred N)
    let B₂ := lagrangeRight E e S d α₂ γ₂ (pred N)
    Separates M x E S d N (hcatMat A₁ A₂ d m m) (hcatMat B₁ B₂ d m m) (m + m) := by
  intro m A₁ A₂ B₁ B₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ipra_fact [ord, iS, iα₁, iα₂, iγ₁, iγ₂] =>
      integer_hcat
        (lagrangeLeft_integer (pred N) ord.andE₂.andE₁ iS iα₁ iγ₁)
        (lagrangeLeft_integer (pred N) ord.andE₂.andE₁ iS iα₂ iγ₂)
  · exact ipra_fact [ord, iα₁, iα₂] =>
      integer_hcat
        (lagrangeRight_integer (pred N) ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ iα₁)
        (lagrangeRight_integer (pred N) ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ iα₂)
  · exact ipra_fact [ord, hcomb] =>
      ipra_chain matEq_trans [
        filtered_hcat E d A₁ A₂ B₁ B₂ (identityMat d) m m,
        matAdd_congr_matEq
          (lagrangeFilter_identity (pred N) ord.andE₁.andE₁)
          (lagrangeFilter_identity (pred N) ord.andE₁.andE₁),
        matEq_symm (regRep_add E d _ _),
        regRep_congr_matEq hcomb,
        isRatAlg_leftUnit ord.andE₁.andE₁.andE₁]
  · exact ipra_fact [hN, ord, act] =>
      annihilates_hcat
        (lagrangeFilter_annihilates (α := α₁) (γ := γ₁) hN ord.andE₁.andE₁ act)
        (lagrangeFilter_annihilates (α := α₂) (γ := γ₂) hN ord.andE₁.andE₁ act)

private theorem power_intertwine {n : ℕ} {Δ : List (Fm PTm n)} {B V S d : PTm n} (k : PTm n)
    (hcomm : Δ ⊢[PRAAx] matEq (matMul B V d d d) (matMul S B d d d) d d) :
    Δ ⊢[PRAAx] matEq (matMul B (power V d k) d d d) (matMul (power S d k) B d d d) d d := by
  ipra_binduct k using [subst_matEq, subst_matMul, subst_power]
  · exact ipra_chain matEq_trans [
      matMul_congr_right B d d d (matEq_of_eq (power_zero V d)),
      matMul_id_right B d d,
      matEq_symm (matMul_id_left B d d),
      matMul_congr_left B d d d (matEq_symm (matEq_of_eq (power_zero S d)))]
  · ipra_step [ih] with [hcomm] using [subst_matEq, subst_matMul, subst_power]
    ipra_scope j sh Δ2
    let B' := sh B
    let V' := sh V
    let S' := sh S
    let d' := sh d
    exact ipra_chain matEq_trans [
      matMul_congr_right B' d' d' d' (matEq_of_eq (power_succ V' d' j)),
      matEq_symm (matMul_assoc B' V' (power V' d' j) d' d' d' d'),
      matMul_congr_left (power V' d' j) d' d' d' hcomm,
      matMul_assoc S' B' (power V' d' j) d' d' d' d',
      matMul_congr_right S' d' d' d' ih,
      matEq_symm (matMul_assoc S' (power S' d' j) B' d' d' d' d'),
      matMul_congr_left B' d' d' d' (matEq_symm (matEq_of_eq (power_succ S' d' j)))]

/-- `embedOver` intertwines every power `power S p.d k` with `power (transportMatrix p p S) p.d k`. -/
theorem embedOver_power_transportMatrix {M : PRAModel} {x : M.V} {p : OrderProgram} {S X : PTm 1}
    (k : PTm 1)
    (t : UnitalTransport M x p p S)
    (act : respects p.E S p.d ∈ theory M x)
    (iX : integerRect X p.d one ∈ theory M x) :
    matEq (matMul (power (transportMatrix p p S) p.d k) (embedOver p X) p.d p.d one)
      (embedOver p (matMul (power S p.d k) X p.d p.d one)) p.d one ∈ theory M x := by
  have hcomm := t.commute (action_of_respects (p := p) t.source act)
  ipra_derive [ord := t.source, iS := t.integral, iX, hcomm]
  have bf := OrderProgram.basis_data (p := p) ord
  have hpc := power_intertwine k hcomm
  have sX := embedOver_spec ord iX
  have sSX := embedOver_spec ord (integer_mul (integer_power k iS) iX)
  exact RationalKernelProduct.cancel_left bf.andE₂.andE₁ (ipra_chain matEq_trans [
    matEq_symm (matMul_assoc p.basis (power (transportMatrix p p S) p.d k) (embedOver p X) p.d p.d p.d one),
    matMul_congr_left (embedOver p X) p.d p.d one hpc,
    matMul_assoc (power S p.d k) p.basis (embedOver p X) p.d p.d p.d one,
    matMul_congr_right (power S p.d k) p.d p.d one sX.andE₂,
    RationalMatrixScaling.scaleMat_mul_left (natCode p.denom) (power S p.d k) X p.d p.d one,
    matEq_symm sSX.andE₂])

private theorem lagrangeProd_over_invariant {n : ℕ} {Δ : List (Fm PTm n)}
    {E e D G C S V d α α' e' : PTm n} (k : PTm n)
    (ord : Δ ⊢[PRAAx] orderData E e d D)
    (ig : Δ ⊢[PRAAx] integerRect G d d)
    (pg : Δ ⊢[PRAAx] le one (RationalIntegralAdjugate.weight G d))
    (hc : Δ ⊢[PRAAx] le one C)
    (closed : Δ ⊢[PRAAx] overClosed E G d C)
    (hcomm : Δ ⊢[PRAAx] matEq (matMul G V d d d) (matMul S G d d d) d d)
    (hα : Δ ⊢[PRAAx] matEq (matMul G α' d d one) (scaleMat (natCode C) α d one) d one)
    (he : Δ ⊢[PRAAx] matEq (matMul G e' d d one) (scaleMat (natCode C) e d one) d one) :
    Δ ⊢[PRAAx] matEq (matMul G (lagrangeProd (overTable E G d C) e' V d α' k) d d one)
      (scaleMat (natCode C) (lagrangeProd E e S d α k) d one) d one := by
  ipra_binduct k using [subst_matEq, subst_matMul, subst_lagrangeProd, subst_overTable,
    subst_scaleMat, RationalSignedInteger.subst_natCode, subst_orderData, subst_integerRect,
    RationalIntegralAdjugate.subst_weight, subst_overClosed]
  · exact ipra_chain matEq_trans [
      matMul_congr_right G d d one (matEq_of_eq (lagrangeProd_zero _ e' V d α')),
      he,
      scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm (matEq_of_eq (lagrangeProd_zero E e S d α)))]
  · ipra_step [ih] with [ord, ig, pg, hc, closed, hcomm, hα] using
      [subst_matEq, subst_matMul, subst_lagrangeProd, subst_overTable, subst_scaleMat,
       RationalSignedInteger.subst_natCode, subst_orderData, subst_integerRect,
       RationalIntegralAdjugate.subst_weight, subst_overClosed]
    ipra_scope j sh Δ2
    let E' := sh E
    let e0 := sh e
    let d' := sh d
    let G' := sh G
    let C' := sh C
    let S' := sh S
    let V' := sh V
    let α0 := sh α
    let α1 := sh α'
    let e1 := sh e'
    let T' := overTable E' G' d' C'
    let L0 := lagrangeProd E' e0 S' d' α0 j
    let L1 := lagrangeProd T' e1 V' d' α1 j
    let δ0 := matSub α0 (matMul (power S' d' (succ j)) α0 d' d' one) d' one
    let δ1 := matSub α1 (matMul (power V' d' (succ j)) α1 d' d' one) d' one
    have hVα : Δ2 ⊢[PRAAx] matEq (matMul G' (matMul (power V' d' (succ j)) α1 d' d' one) d' d' one)
        (scaleMat (natCode C') (matMul (power S' d' (succ j)) α0 d' d' one) d' one) d' one :=
      ipra_chain matEq_trans [
        matEq_symm (matMul_assoc G' (power V' d' (succ j)) α1 d' d' d' one),
        matMul_congr_left α1 d' d' one (power_intertwine (succ j) hcomm),
        matMul_assoc (power S' d' (succ j)) G' α1 d' d' d' one,
        matMul_congr_right (power S' d' (succ j)) d' d' one hα,
        RationalMatrixScaling.scaleMat_mul_left (natCode C') (power S' d' (succ j)) α0 d' d' one]
    have hδ : Δ2 ⊢[PRAAx] matEq (matMul G' δ1 d' d' one) (scaleMat (natCode C') δ0 d' one) d' one :=
      ipra_chain matEq_trans [
        matMul_sub_right G' α1 (matMul (power V' d' (succ j)) α1 d' d' one) d' d' one,
        matSub_congr_matEq hα hVα,
        matEq_symm (RationalMatrixTraceAndProjectors.scaleMat_sub (natCode C') α0 _ d' one)]
    have hprod_scaled : Δ2 ⊢[PRAAx] matEq
        (scaleMat (natCode C') (matMul G' (algMul T' d' L1 δ1) d' d' one) d' one)
        (scaleMat (natCode C') (scaleMat (natCode C') (algMul E' d' L0 δ0) d' one) d' one) d' one :=
      ipra_chain matEq_trans [
        over_product L1 δ1 ord ig pg hc closed,
        matMul_congr_left (matMul G' δ1 d' d' one) d' d' one (regRep_congr_matEq ih),
        matMul_congr_right (regRep E' d' (scaleMat (natCode C') L0 d' one)) d' d' one hδ,
        matMul_congr_left (scaleMat (natCode C') δ0 d' one) d' d' one
          (RationalStarAlgebraTraceForm.regRep_scale (natCode C') E' d' L0),
        RationalMatrixScaling.scaleMat_mul_right (natCode C') (regRep E' d' L0)
          (scaleMat (natCode C') δ0 d' one) d' d' one,
        scaleMat_congr_matEq (rationalEq_refl _)
          (scaleMat_mul_left (natCode C') (regRep E' d' L0) δ0 d' d' one)]
    have hstep := RationalLevelBasis.cancel_scale hc hprod_scaled
    exact ipra_chain matEq_trans [
      matMul_congr_right G' d' d' one (matEq_of_eq (lagrangeProd_succ T' e1 V' d' α1 j)),
      hstep,
      scaleMat_congr_matEq (rationalEq_refl _)
        (matEq_symm (matEq_of_eq (lagrangeProd_succ E' e0 S' d' α0 j)))]

/-- `embedOver` transports `lagrangeProd` from `p` to `p.enlarged` under `transportMatrix p p S`. -/
theorem embedOver_lagrangeProd {M : PRAModel} {x : M.V} {p : OrderProgram} {S α : PTm 1}
    (k : PTm 1)
    (t : UnitalTransport M x p p S)
    (act : respects p.E S p.d ∈ theory M x)
    (iα : integerRect α p.d one ∈ theory M x) :
    matEq (lagrangeProd p.enlarged.E p.enlarged.e (transportMatrix p p S) p.d (embedOver p α) k)
      (embedOver p (lagrangeProd p.E p.e S p.d α k)) p.d one ∈ theory M x := by
  have hcomm := t.commute (action_of_respects (p := p) t.source act)
  ipra_derive [ord := t.source, iS := t.integral, iα, hcomm]
  have ch := OrderProgram.chosen (p := p) ord
  have bf := OrderProgram.basis_data (p := p) ord
  have closed := stabilizer_closure ord ch.andE₁ ch.andE₂.andE₁ ch.andE₂.andE₂
  have sα := embedOver_spec ord iα
  have se := embedOver_spec ord ord.andE₂.andE₂.andE₁
  have iL := lagrangeProd_integer k ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ iS iα
  have sL := embedOver_spec ord iL
  have hinv := lagrangeProd_over_invariant k ord bf.andE₁ bf.andE₂.andE₁ ch.andE₂.andE₁ closed hcomm sα.andE₂ se.andE₂
  exact RationalKernelProduct.cancel_left bf.andE₂.andE₁ (matEq_trans hinv (matEq_symm sL.andE₂))

/-- Transport a single integral degree-`N` Lagrange witness on `p` to `Separates` on `p.enlarged`. -/
theorem enlarged_cyclic_separates_of_one_lagrange {M : PRAModel} {x : M.V}
    {p : OrderProgram} {S N α γ : PTm 1}
    (hN : le one N ∈ theory M x)
    (t : UnitalTransport M x p p S)
    (act : respects p.E S p.d ∈ theory M x)
    (iα : integerRect α p.d one ∈ theory M x)
    (iγ : integerRect γ p.d one ∈ theory M x)
    (hunit : matEq (algMul p.E p.d γ (lagrangeProd p.E p.e S p.d α (pred N)))
      p.e p.d one ∈ theory M x) :
    let V := transportMatrix p p S
    Separates M x p.enlarged.E V p.d N
      (lagrangeLeft p.enlarged.E p.enlarged.e V p.d (embedOver p α) (embedOver p γ) (pred N))
      (lagrangeRight p.enlarged.E p.enlarged.e V p.d (embedOver p α) (embedOver p γ) (pred N))
      (pw two (pred N)) := by
  intro V
  have ordE : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory M x :=
    ipra_fact [ord := t.source] => OrderProgram.enlarged_data (p := p) ord
  have iV : integerRect V p.d p.d ∈ theory M x :=
    (t.matrix (action_of_respects (p := p) t.source act)).1
  have actE : respects p.enlarged.E V p.d ∈ theory M x :=
    t.respects_matrix act
  have eiα : integerRect (embedOver p α) p.d one ∈ theory M x :=
    ipra_fact [ord := t.source, iα] => (embedOver_spec ord iα).andE₁
  have eiγ : integerRect (embedOver p γ) p.d one ∈ theory M x :=
    ipra_fact [ord := t.source, iγ] => (embedOver_spec ord iγ).andE₁
  have hL := embedOver_lagrangeProd (pred N) t act iα
  have hunitE : matEq (algMul p.enlarged.E p.d (embedOver p γ)
      (lagrangeProd p.enlarged.E p.enlarged.e V p.d (embedOver p α) (pred N)))
      p.enlarged.e p.d one ∈ theory M x := by
    ipra_derive [ord := t.source, iS := t.integral, iα, iγ, hL, hunit]
    have iLP := lagrangeProd_integer (pred N) ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ iS iα
    have ip := integer_product ord.andE₂.andE₁ iγ iLP
    have sp := embedOver_spec ord ip
    have bf := (OrderProgram.basis_data (p := p) ord)
    have hemb_unit : _ ⊢[PRAAx] matEq (embedOver p (algMul p.E p.d γ (lagrangeProd p.E p.e S p.d α (pred N))))
        p.enlarged.e p.d one :=
      RationalKernelProduct.cancel_left bf.andE₂.andE₁ (ipra_chain matEq_trans [
        sp.andE₂,
        scaleMat_congr_matEq (rationalEq_refl _) hunit,
        matEq_symm bf.andE₂.andE₂])
    exact ipra_chain matEq_trans [
      matMul_congr_right _ p.d p.d one hL,
      matEq_symm (embedOver_mul ord iγ iLP),
      hemb_unit]
  exact cyclic_separates_of_one_lagrange hN ordE iV actE eiα eiγ hunitE

/-- Transport a 2-pair integral degree-`N` Lagrange witness on `p` to `Separates` on `p.enlarged`. -/
theorem enlarged_cyclic_separates_of_two_lagrange {M : PRAModel} {x : M.V}
    {p : OrderProgram} {S N α₁ α₂ γ₁ γ₂ : PTm 1}
    (hN : le one N ∈ theory M x)
    (t : UnitalTransport M x p p S)
    (act : respects p.E S p.d ∈ theory M x)
    (iα₁ : integerRect α₁ p.d one ∈ theory M x)
    (iα₂ : integerRect α₂ p.d one ∈ theory M x)
    (iγ₁ : integerRect γ₁ p.d one ∈ theory M x)
    (iγ₂ : integerRect γ₂ p.d one ∈ theory M x)
    (hcomb : matEq
      (matAdd (algMul p.E p.d γ₁ (lagrangeProd p.E p.e S p.d α₁ (pred N)))
        (algMul p.E p.d γ₂ (lagrangeProd p.E p.e S p.d α₂ (pred N))) p.d one)
      p.e p.d one ∈ theory M x) :
    let V := transportMatrix p p S
    let m := pw two (pred N)
    let A₁ := lagrangeLeft p.enlarged.E p.enlarged.e V p.d (embedOver p α₁) (embedOver p γ₁) (pred N)
    let A₂ := lagrangeLeft p.enlarged.E p.enlarged.e V p.d (embedOver p α₂) (embedOver p γ₂) (pred N)
    let B₁ := lagrangeRight p.enlarged.E p.enlarged.e V p.d (embedOver p α₁) (embedOver p γ₁) (pred N)
    let B₂ := lagrangeRight p.enlarged.E p.enlarged.e V p.d (embedOver p α₂) (embedOver p γ₂) (pred N)
    Separates M x p.enlarged.E V p.d N (hcatMat A₁ A₂ p.d m m) (hcatMat B₁ B₂ p.d m m) (m + m) := by
  intro V m A₁ A₂ B₁ B₂
  have ordE : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory M x :=
    ipra_fact [ord := t.source] => OrderProgram.enlarged_data (p := p) ord
  have iV : integerRect V p.d p.d ∈ theory M x :=
    (t.matrix (action_of_respects (p := p) t.source act)).1
  have actE : respects p.enlarged.E V p.d ∈ theory M x :=
    t.respects_matrix act
  have eiα₁ : integerRect (embedOver p α₁) p.d one ∈ theory M x :=
    ipra_fact [ord := t.source, iα₁] => (embedOver_spec ord iα₁).andE₁
  have eiα₂ : integerRect (embedOver p α₂) p.d one ∈ theory M x :=
    ipra_fact [ord := t.source, iα₂] => (embedOver_spec ord iα₂).andE₁
  have eiγ₁ : integerRect (embedOver p γ₁) p.d one ∈ theory M x :=
    ipra_fact [ord := t.source, iγ₁] => (embedOver_spec ord iγ₁).andE₁
  have eiγ₂ : integerRect (embedOver p γ₂) p.d one ∈ theory M x :=
    ipra_fact [ord := t.source, iγ₂] => (embedOver_spec ord iγ₂).andE₁
  have hL₁ := embedOver_lagrangeProd (pred N) t act iα₁
  have hL₂ := embedOver_lagrangeProd (pred N) t act iα₂
  have hcombE : matEq
      (matAdd
        (algMul p.enlarged.E p.d (embedOver p γ₁)
          (lagrangeProd p.enlarged.E p.enlarged.e V p.d (embedOver p α₁) (pred N)))
        (algMul p.enlarged.E p.d (embedOver p γ₂)
          (lagrangeProd p.enlarged.E p.enlarged.e V p.d (embedOver p α₂) (pred N))) p.d one)
      p.enlarged.e p.d one ∈ theory M x := by
    ipra_derive [ord := t.source, iS := t.integral, iα₁, iα₂, iγ₁, iγ₂, hL₁, hL₂, hcomb]
    have iLP₁ := lagrangeProd_integer (pred N) ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ iS iα₁
    have iLP₂ := lagrangeProd_integer (pred N) ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ iS iα₂
    have ip₁ := integer_product ord.andE₂.andE₁ iγ₁ iLP₁
    have ip₂ := integer_product ord.andE₂.andE₁ iγ₂ iLP₂
    have ssum := embedOver_spec ord (integer_add ip₁ ip₂)
    have bf := OrderProgram.basis_data (p := p) ord
    have hunit_e : _ ⊢[PRAAx] matEq
        (embedOver p (matAdd (algMul p.E p.d γ₁ (lagrangeProd p.E p.e S p.d α₁ (pred N)))
          (algMul p.E p.d γ₂ (lagrangeProd p.E p.e S p.d α₂ (pred N))) p.d one))
        p.enlarged.e p.d one :=
      RationalKernelProduct.cancel_left bf.andE₂.andE₁ (ipra_chain matEq_trans [
        ssum.andE₂,
        scaleMat_congr_matEq (rationalEq_refl _) hcomb,
        matEq_symm bf.andE₂.andE₂])
    exact ipra_chain matEq_trans [
      matAdd_congr_matEq
        (matEq_trans (matMul_congr_right _ p.d p.d one hL₁) (matEq_symm (embedOver_mul ord iγ₁ iLP₁)))
        (matEq_trans (matMul_congr_right _ p.d p.d one hL₂) (matEq_symm (embedOver_mul ord iγ₂ iLP₂))),
      matEq_symm (embedOver_add ord ip₁ ip₂),
      hunit_e]
  exact cyclic_separates_of_two_lagrange hN ordE iV actE eiα₁ eiα₂ eiγ₁ eiγ₂ hcombE

/-- Direct degree-`N` Hilbert 90 corollary from a 2-pair integral Lagrange witness on `p`. -/
theorem enlarged_cyclic_hilbert90_of_two_lagrange {M : PRAModel} {x : M.V}
    {p q : OrderProgram} {S P I N U r α₁ α₂ γ₁ γ₂ : PTm 1}
    (c : CyclicInclusion M x p q S P I N)
    (t : UnitalTransport M x p p S)
    (act : respects p.E S p.d ∈ theory M x)
    (iα₁ : integerRect α₁ p.d one ∈ theory M x)
    (iα₂ : integerRect α₂ p.d one ∈ theory M x)
    (iγ₁ : integerRect γ₁ p.d one ∈ theory M x)
    (iγ₂ : integerRect γ₂ p.d one ∈ theory M x)
    (hcomb : matEq
      (matAdd (algMul p.E p.d γ₁ (lagrangeProd p.E p.e S p.d α₁ (pred N)))
        (algMul p.E p.d γ₂ (lagrangeProd p.E p.e S p.d α₂ (pred N))) p.d one)
      p.e p.d one ∈ theory M x)
    (iu : integerRect U p.d one ∈ theory M x)
    (hr : le one r ∈ theory M x)
    (hn : matEq (inst2 (cyclicReader p q (transportMatrix p p S) P N) U (var 0))
      (scaleMat (natCode (pw r N)) q.enlarged.e q.d one) q.d one ∈ theory M x) :
    let V := transportMatrix p p S
    let γ := twistedWitness p.enlarged.E V p.d U r N
    (integerRect γ p.d one ⋏ neg (RationalOrthogonalBasis.vecZero γ p.d) ⋏
      matEq (algMul p.enlarged.E p.d U (matMul V γ p.d p.d one))
        (scaleMat (natCode r) γ p.d one) p.d one) ∈ theory M x :=
  c.hilbert90 (enlarged_cyclic_separates_of_two_lagrange c.cyclic.descent.positive t act iα₁ iα₂ iγ₁ iγ₂ hcomb) iu hr hn

/-- Construct a degree-`N` `Separates` filter on `p.enlarged` from any two integral Lagrange
products satisfying `δ₁ · L₁ ≈ q₁ · e` and `δ₂ · L₂ ≈ q₂ · e` with `gcd q₁ q₂ = 1`. -/
theorem enlarged_cyclic_separates_of_coprime_lagrange_bezout {M : PRAModel} {x : M.V}
    {p : OrderProgram} {S N α₁ α₂ δ₁ δ₂ q₁ q₂ : PTm 1}
    (hN : le one N ∈ theory M x)
    (t : UnitalTransport M x p p S)
    (act : respects p.E S p.d ∈ theory M x)
    (hq₁ : le one q₁ ∈ theory M x)
    (hq₂ : le one q₂ ∈ theory M x)
    (hcop : (gcd q₁ q₂ ≐ one) ∈ theory M x)
    (iα₁ : integerRect α₁ p.d one ∈ theory M x)
    (iα₂ : integerRect α₂ p.d one ∈ theory M x)
    (iδ₁ : integerRect δ₁ p.d one ∈ theory M x)
    (iδ₂ : integerRect δ₂ p.d one ∈ theory M x)
    (hval₁ : matEq (algMul p.E p.d δ₁ (lagrangeProd p.E p.e S p.d α₁ (pred N)))
      (scaleMat (natCode q₁) p.e p.d one) p.d one ∈ theory M x)
    (hval₂ : matEq (algMul p.E p.d δ₂ (lagrangeProd p.E p.e S p.d α₂ (pred N)))
      (scaleMat (natCode q₂) p.e p.d one) p.d one ∈ theory M x) :
    let u := bezoutPosLeft q₁ q₂
    let v := bezoutPosRight q₁ q₂
    let γ₁ := scaleMat (natCode u) δ₁ p.d one
    let γ₂ := matNeg (scaleMat (natCode v) δ₂ p.d one) p.d one
    let V := transportMatrix p p S
    let m := pw two (pred N)
    let A₁ := lagrangeLeft p.enlarged.E p.enlarged.e V p.d (embedOver p α₁) (embedOver p γ₁) (pred N)
    let A₂ := lagrangeLeft p.enlarged.E p.enlarged.e V p.d (embedOver p α₂) (embedOver p γ₂) (pred N)
    let B₁ := lagrangeRight p.enlarged.E p.enlarged.e V p.d (embedOver p α₁) (embedOver p γ₁) (pred N)
    let B₂ := lagrangeRight p.enlarged.E p.enlarged.e V p.d (embedOver p α₂) (embedOver p γ₂) (pred N)
    Separates M x p.enlarged.E V p.d N (hcatMat A₁ A₂ p.d m m) (hcatMat B₁ B₂ p.d m m) (m + m) := by
  intro u v γ₁ γ₂ V m A₁ A₂ B₁ B₂
  have iγ₁ : integerRect γ₁ p.d one ∈ theory M x :=
    ipra_fact [iδ₁] => integer_scale u iδ₁
  have iγ₂ : integerRect γ₂ p.d one ∈ theory M x :=
    ipra_fact [iδ₂] => integer_neg (integer_scale v iδ₂)
  have hcomb : matEq
      (matAdd (algMul p.E p.d γ₁ (lagrangeProd p.E p.e S p.d α₁ (pred N)))
        (algMul p.E p.d γ₂ (lagrangeProd p.E p.e S p.d α₂ (pred N))) p.d one)
      p.e p.d one ∈ theory M x := by
    ipra_derive [hcop, hq₁, hq₂, hval₁, hval₂]
    have hbez := bezout_pos_eq hcop hq₁ hq₂
    have ht₁ := ipra_chain matEq_trans [
      matMul_congr_left _ p.d p.d one (RationalStarAlgebraTraceForm.regRep_scale (natCode u) p.E p.d δ₁),
      RationalMatrixScaling.scaleMat_mul_right (natCode u) (regRep p.E p.d δ₁) _ p.d p.d one,
      scaleMat_congr_matEq (rationalEq_refl _) hval₁,
      RationalMatrixValuation.nat_scale_mul u q₁ p.e p.d one]
    have ht₂ := ipra_chain matEq_trans [
      matMul_congr_left _ p.d p.d one (regRep_neg p.E p.d (scaleMat (natCode v) δ₂ p.d one)),
      matMul_neg_left _ _ p.d p.d one,
      matNeg_congr_matEq (ipra_chain matEq_trans [
        matMul_congr_left _ p.d p.d one (RationalStarAlgebraTraceForm.regRep_scale (natCode v) p.E p.d δ₂),
        RationalMatrixScaling.scaleMat_mul_right (natCode v) (regRep p.E p.d δ₂) _ p.d p.d one,
        scaleMat_congr_matEq (rationalEq_refl _) hval₂,
        RationalMatrixValuation.nat_scale_mul v q₂ p.e p.d one])]
    exact ipra_chain matEq_trans [
      matAdd_congr_matEq ht₁ ht₂,
      matAdd_congr_matEq (RationalMatrixValuation.nat_scale_congr p.e p.d one hbez) (matEq_refl _ p.d one),
      matAdd_congr_matEq (matEq_symm (RationalMatrixValuation.nat_scale_add (v * q₂) one p.e p.d one))
        (matEq_refl _ p.d one),
      matAdd_congr_matEq (RationalBlockTriangular.matAdd_comm _ _ p.d one) (matEq_refl _ p.d one),
      matAdd_assoc (scaleMat (natCode one) p.e p.d one) (scaleMat (natCode (v * q₂)) p.e p.d one) _ p.d one,
      matAdd_congr_matEq (matEq_refl _ p.d one) (matAdd_neg_cancel _ p.d one),
      matAdd_zero_right _ p.d one,
      scaleMat_one p.e p.d one]
  exact enlarged_cyclic_separates_of_two_lagrange hN t act iα₁ iα₂ iγ₁ iγ₂ hcomb

/-- End-to-end exact equality `(maximalCyclicQuotient p q S P N).card ≐ N` combining Wave 89's
degree-`N` block-shift fixed-axis theorem with a 2-pair integral Lagrange witness on `p`. -/
theorem blockShift_maximalCyclicQuotient_card_eq_of_two_lagrange
    {M : PRAModel} {x : M.V} {p q : OrderProgram}
    {B U N α₁ α₂ γ₁ γ₂ m β J B_r H T : PTm 1} {V₁ V₂ : PTm 2}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (dim : (p.d ≐ N * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable p.E q.E B N q.d p.d ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d N ∈ theory M x)
    (iα₁ : integerRect α₁ p.d one ∈ theory M x)
    (iα₂ : integerRect α₂ p.d one ∈ theory M x)
    (iγ₁ : integerRect γ₁ p.d one ∈ theory M x)
    (iγ₂ : integerRect γ₂ p.d one ∈ theory M x)
    (hcomb : matEq
      (matAdd (algMul p.E p.d γ₁ (lagrangeProd p.E p.e (blockPowerAction U N q.d) p.d α₁ (pred N)))
        (algMul p.E p.d γ₂ (lagrangeProd p.E p.e (blockPowerAction U N q.d) p.d α₂ (pred N))) p.d one)
      p.e p.d one ∈ theory M x)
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
  have axis := blockShift_cyclicFixedAxis ord_p ord_q hN dim unit_p unit_q htab hB hcyc
  have f := enlarged_cyclic_separates_of_two_lagrange hN axis.generator axis.action
    iα₁ iα₂ iγ₁ iγ₂ hcomb
  exact blockShift_maximalCyclicQuotient_card_eq_of_base_rows ord_p ord_q hN dim unit_p unit_q
    htab hB hcyc f dim2 count b j live base trace

end PublicSeparates

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

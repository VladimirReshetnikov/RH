import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Foundations.BoundedInduction
import IPRADerivations.Core.Chain
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-!
# Sylvester's Criterion, Rational Loewner Order Calculus, Fischer's Inequality, and Block Hadamard Bounds

General rational linear algebra module (outside `GRH/`):

1. **Section 1 (Sylvester's leading-principal-minor criterion)**:
   defines `leadingPrincipalMinorsPos H m` (`∀ k < m, 0 < det (subMat H 0 0 (succ k) (succ k))`)
   and proves `positive_determinant_of_positivePivots`, `sylvester_iff`
   (`positivePivots H m ↔ leadingPrincipalMinorsPos H m`), and `sylvester_posDef_iff`
   (`posDef H m ↔ leadingPrincipalMinorsPos H m`).
2. **Section 2 (Rational Loewner partial order calculus)**:
   proves reflexivity, transitivity, congruence, PSD-difference characterization
   (`loewnerLe_iff_posSemiDef_matSub`), scaling, addition, Gram pullbacks, principal-submatrix
   monotonicity, automatic positive-pivot preservation (`positivePivots_of_loewnerLe`), Schur
   complement monotonicity (`loewnerLe_blockSchur`), pivot monotonicity (`loewnerLe_pivot_le`),
   determinant monotonicity (`loewnerLe_determinant_le`, `determinant_le_of_add_psd`,
   `determinant_le_of_gram_add_auto`), and order reversal under matrix inversion
   (`loewnerLe_ratInv`) via a sum of two Gram matrices (`ratInv_sub_gram`).
3. **Section 3 (Fischer's inequality and uniform / trace-form block Hadamard inequalities)**:
   proves `fischer_inequality` (`det M (p + q) ≤ det M₁₁ * det M₂₂`), uniform `h × h`
   `block_hadamard_inequality` (`det M (v * h) ≤ ∏_{r < v} det (blk M r r h)`),
   `traceForm_block_hadamard`, and `hermitian_block_hadamard`
   (`det G (v * h) ≤ ∏_{r < v} det (blk G r r h)` when `traceForm T G v h` is symmetric with
   positive pivots and `0 < det T h`).
4. **Section 4**: `#print axioms` audit for every public theorem.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalLoewnerAndFischer

open_ipra
open RationalRepresentationOrder (scalar_one_positive nonneg_num_of_rationalLE_zero)
open LeanProofs.IPRA.Order (zero_lt_one)
open LeanProofs.IPRA (one inst2 subst_inst2 subst_repl_shift)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArgmin
  (rationalEq rationalLE subst_rationalEq subst_rationalLE rationalLE_congr reflexive transitive)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative multiply_monotone_right)
open RationalArithmetic (add multiply negative subst_add subst_multiply subst_negative)
open RationalDivision
  (subtract subst_subtract positive subst_positive rationalEq_of_eq rationalEq_symm rationalEq_trans
   rationalEq_recode rationalEq_multiply_congr add_subtract_cancel add_zero_left add_zero_right
   subtract_self multiply_one_left multiply_one_right positive_nonzero)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero power_succ)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalMatrixAlgebra
  (cell_congr identityMat subst_identityMat identityMat_diag matEq subst_matEq matEq_intro matEq_at
   matEq_refl matEq_symm matEq_trans determinant_congr determinant_congr_matEq determinant_matMul
   determinant_identityMat matMul subst_matMul matMul_congr_left matMul_inverse_pair_right)
open RationalBlockMatrices (subMat subst_subMat subMat_at vcatMat)
open RationalBlockTriangular (zeroMat matNeg subst_matNeg matAdd subst_matAdd matAdd_congr_matEq)
open RationalKroneckerProduct (determinant_zero)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at determinant_scaleMat)
open RationalLocalLattice (subMat_zero_at)
open RationalLocalDefect (matEq_subMat)
open RationalBlockSchur (blockSchur subst_blockSchur determinant_blockSchur blk subst_blk)
open RationalSymmetricFactorization
  (symmetric subst_symmetric symmetric_at positivePivots subst_positivePivots symmetric_positive_nonzero
   pivot subst_pivot residual subst_residual residual_congr)
open RationalPositiveDefiniteInverse
  (ratInv ratInv_symmetric symmetric_to_matEq_transpose symmetric_of_matEq_transpose quadForm
   subst_quadForm quadForm_nonneg stdBasisVec positive_mul rationalLE_of_rationalEq
   rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right rationalLE_add_nonneg
   rationalLE_mul_nonneg ratInv_mul_left ratInv_mul_right)
open RationalMatrixTraceAndProjectors
  (matSub subst_matSub matSub_congr_matEq matAdd_sub_cancel metricGram subst_metricGram metricGram_symmetric
   matMul_sub_right)
open RationalOrthogonalBasis
  (positivePivots_zero positivePivots_congr positivePivots_congr_matEq positivePivots_one_iff
   positivePivots_bordered_mp positivePivots_bordered_mpr positive_congr positive_nonneg
   positive_of_rationalEq positive_of_le_pos positive_left_of_mul_pos subMat_residual_eq_blockSchur
   subMat_full symmetric_congr_matEq)
open RationalPositiveDefiniteEquivalence
  (posSemiDef_congr_matEq posSemiDef_metricGram posSemiDef posDef loewnerLe subst_posSemiDef
   subst_posDef subst_loewnerLe posSemiDef_at posDef_at loewnerLe_at quadForm_congr_dim
   quadForm_congr_matEq quadForm_matAdd_metric quadForm_matSub_metric quadForm_scaleMat
   quadForm_metricGram quadForm_stdBasisVec quadForm_vcat_zero_bot quadForm_vcat_zero_top
   subMat_bot_left_eq_transpose quadForm_schur_split quadForm_schurLift positivePivots_of_posDef
   posDef_of_positivePivots posDef_iff_positivePivots posSemiDef_of_positivePivots
   symmetric_principal_subMat symmetric_matAdd symmetric_matSub positivePivots_principal_subMat
   positivePivots_ratInv schurShiftVec)
open RationalStarAlgebraTraceForm (traceForm subst_traceForm blk_traceForm determinant_traceForm)
open RationalLiftChainExchange (ratProd subst_ratProd ratProd_zero ratProd_succ)
open RationalPrimeValuation (nonzero subst_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Local Helpers -/

@[simp] private theorem subst_inst_shift {k : ℕ} (u t : PTm k) :
    Syn.subst (Syn.inst u) (Syn.shift t) = t := by
  rw [Syn.subst_shift]
  change Syn.subst var t = t
  exact Syn.subst_id t

@[simp] private theorem up_var_zero {k l : ℕ} (σ : Fin k → PTm l) :
    Syn.up σ 0 = var 0 := by
  simp only [Syn.up_zero]

@[simp] private theorem subst_up_shift_var {k : ℕ} (t : PTm k) :
    Syn.subst (Syn.up (fun i : Fin k => var i.succ)) (Syn.subst (fun i : Fin k => var i.succ) t) =
      Syn.subst (fun i : Fin (k + 1) => var i.succ) (Syn.subst (fun i : Fin k => var i.succ) t) := by
  change Syn.subst (Syn.up (fun i : Fin k => var i.succ)) (Syn.shift t) =
    Syn.shift (Syn.subst (fun i : Fin k => var i.succ) t)
  rw [Syn.subst_shift, Syn.shift_subst]
  simp

@[simp] private theorem subst_zero' {k l : ℕ} (σ : Fin k → PTm l) :
    Syn.subst σ (zero : PTm k) = (zero : PTm l) := by
  simp [PTm.subst_zero]

@[simp] private theorem subst_one' {k l : ℕ} (σ : Fin k → PTm l) :
    Syn.subst σ (one : PTm k) = (one : PTm l) := by
  simp [one, PTm.subst_succ, PTm.subst_zero]

private theorem posDef_shift {A m : PTm n} (h : Γ ⊢[PRAAx] posDef A m) :
    (Γ.map Fm.shift) ⊢[PRAAx] posDef (Syn.shift A) (Syn.shift m) := by
  simpa only [Fm.shift, Syn.shift, subst_posDef] using h.shift

private theorem loewnerLe_shift {A B m : PTm n} (h : Γ ⊢[PRAAx] loewnerLe A B m) :
    (Γ.map Fm.shift) ⊢[PRAAx] loewnerLe (Syn.shift A) (Syn.shift B) (Syn.shift m) := by
  simpa only [Fm.shift, Syn.shift, subst_loewnerLe] using h.shift

private theorem matEq_subMat_zero_nested (M m k : PTm n) (hkm : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] matEq (subMat (subMat M zero zero m m) zero zero k k) (subMat M zero zero k k) k k := by
  have hk := le_congr (zero_add k).eqSymm (.eqRefl _) hkm
  exact matEq_subMat hk hk (subMat_full M m m)

theorem determinant_one (S : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant S one) (cell S zero zero) := by
  have hEqMat : Γ ⊢[PRAAx] matEq S (scaleMat (cell S zero zero) (identityMat one) one one) one one := by
    refine matEq_intro _ _ one one ?_
    let S₂ := Syn.shift (Syn.shift S)
    let o₂ := Syn.shift (Syn.shift (one : PTm n))
    let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
    let Δ := lt c o₂ :: lt r o₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hr1 : Δ ⊢[PRAAx] lt r one := by simpa only [Δ, o₂, Syn.shift, subst_one'] using Prf.hyp1
    have hc1 : Δ ⊢[PRAAx] lt c one := by simpa only [Δ, o₂, Syn.shift, subst_one'] using Prf.hyp0
    have hr0 : Δ ⊢[PRAAx] r ≐ zero := Order.eq_zero_of_lt_one hr1
    have hc0 : Δ ⊢[PRAAx] c ≐ zero := Order.eq_zero_of_lt_one hc1
    have hId : Δ ⊢[PRAAx] cell (identityMat one) r c ≐ scalarOne :=
      (cell_congr (.eqRefl (identityMat one)) hr0 hc0).eqTrans
        (identityMat_diag one zero zero zero_lt_one zero_lt_one (.eqRefl zero))
    have hSc : Δ ⊢[PRAAx] cell (scaleMat (cell S₂ zero zero) (identityMat o₂) o₂ o₂) r c ≐
        multiply (cell S₂ zero zero) (cell (identityMat o₂) r c) := by
      simpa only [o₂, Syn.shift, subst_one'] using
        scaleMat_at (cell S₂ zero zero) (identityMat one) one one r c hr1 hc1
    have hId' : Δ ⊢[PRAAx] cell (identityMat o₂) r c ≐ scalarOne := by
      simpa only [o₂, Syn.shift, subst_one'] using hId
    have hMul1 : Δ ⊢[PRAAx] rationalEq (multiply (cell S₂ zero zero) (cell (identityMat o₂) r c))
        (cell S₂ r c) :=
      rationalEq_trans (rationalEq_of_eq ((multiply_congr (.eqRefl _) hId').eqTrans (multiply_one_right _)))
        (rationalEq_trans (rationalEq_recode (cell S₂ zero zero))
          (rationalEq_of_eq (cell_congr (.eqRefl S₂) hr0.eqSymm hc0.eqSymm)))
    simpa only [Δ, S₂, o₂, r, c, Syn.shift, subst_scaleMat, subst_identityMat, subst_cell, subst_zero']
      using rationalEq_symm (rationalEq_trans (rationalEq_of_eq hSc) hMul1)
  have hDetEq := determinant_congr_matEq _ _ one hEqMat
  have hScale := determinant_scaleMat (cell S zero zero) (identityMat one) one (Γ := Γ)
  have hP1 : Γ ⊢[PRAAx] power (cell S zero zero) one ≐ multiply scalarOne (cell S zero zero) :=
    (power_succ (cell S zero zero) zero).eqTrans (multiply_congr (power_zero (cell S zero zero)) (.eqRefl _))
  have hPow : Γ ⊢[PRAAx] rationalEq (power (cell S zero zero) one) (cell S zero zero) :=
    rationalEq_trans (rationalEq_of_eq (hP1.eqTrans (multiply_one_left (cell S zero zero))))
      (rationalEq_recode (cell S zero zero))
  have hProd := rationalEq_multiply_congr hPow (determinant_identityMat one (Γ := Γ))
  have hProd1 := rationalEq_trans hProd (rationalEq_trans (rationalEq_of_eq (multiply_one_right _))
    (rationalEq_recode (cell S zero zero)))
  exact ipra_chain rationalEq_trans [hDetEq, hScale, hProd1]

theorem positive_right_of_mul_pos {a b : PTm n}
    (hab : Γ ⊢[PRAAx] positive (multiply a b)) (ha : Γ ⊢[PRAAx] positive a) :
    Γ ⊢[PRAAx] positive b :=
  positive_left_of_mul_pos (positive_congr (multiply_commutative a b) hab) ha

theorem positive_power (a k : PTm n) (ha : Γ ⊢[PRAAx] positive a) :
    Γ ⊢[PRAAx] positive (power a k) := by
  let a₁ := Syn.shift a
  let invFm : Fm PTm (n + 1) := positive (power a₁ (var 0))
  have hAll : Γ ⊢[PRAAx] .all invFm := by
    ipra_binduct_all
    · dsimp only [invFm, a₁]
      simp only [subst_positive, subst_power, Syn.subst_var, Syn.inst_zero, subst_inst_shift]
      exact positive_congr (power_zero a).eqSymm (scalar_one_positive (Γ := Γ))
    · dsimp only [invFm, a₁]
      simp only [subst_positive, subst_power, subst_repl_shift, PTm.subst_succ, Syn.subst_var]
      let Δ := invFm :: Γ.map Fm.shift
      have ha₁ : Δ ⊢[PRAAx] positive a₁ := by
        simpa only [Δ, a₁, Fm.shift, Syn.shift, subst_positive] using ha.shift.wk
      exact positive_congr (power_succ a₁ (var 0)).eqSymm
        (positive_mul (Prf.hyp0 : Δ ⊢[PRAAx] positive (power a₁ (var 0))) ha₁)
  have he := hAll.allE k
  simpa only [invFm, a₁, subst_positive, subst_power, Syn.subst_var, Syn.inst_zero, subst_inst_shift]
    using he

theorem rationalLE_mul_pos_left {c a b : PTm n}
    (hc : Γ ⊢[PRAAx] positive c) (h : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] rationalLE (multiply c a) (multiply c b) :=
  RationalArithmetic.multiply_monotone c a b (le_of_lt hc) h

theorem rationalLE_cancel_pos_left {c a b : PTm n}
    (hc : Γ ⊢[PRAAx] positive c) (h : Γ ⊢[PRAAx] rationalLE (multiply c a) (multiply c b)) :
    Γ ⊢[PRAAx] rationalLE a b :=
  RationalPositiveDefiniteInverse.cancel_positive_rationalLE hc h

private theorem rationalLE_iff_zero_le_subtract (a b : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (rationalLE a b) (rationalLE scalarZero (subtract b a)) := by
  refine .andI (.impI ?_) (.impI ?_)
  · let Δ := rationalLE a b :: Γ
    have hAdd := rationalLE_add_nonneg (Prf.hyp0 : Δ ⊢[PRAAx] rationalLE a b) (reflexive (negative a))
    have h0 : Δ ⊢[PRAAx] rationalEq (add a (negative a)) scalarZero :=
      rationalEq_of_eq (subtract_self a)
    exact rationalLE_of_rationalEq_left h0 hAdd
  · let Δ := rationalLE scalarZero (subtract b a) :: Γ
    have hAdd := rationalLE_add_nonneg (Prf.hyp0 : Δ ⊢[PRAAx] rationalLE scalarZero (subtract b a))
      (reflexive a)
    have hL : Δ ⊢[PRAAx] rationalEq (add scalarZero a) a :=
      rationalEq_trans (rationalEq_of_eq (add_zero_left a)) (rationalEq_recode a)
    have hR : Δ ⊢[PRAAx] rationalEq (add (subtract b a) a) b :=
      rationalEq_trans (rationalEq_of_eq (add_subtract_cancel b a)) (rationalEq_recode b)
    exact rationalLE_of_rationalEq hL hR hAdd

/-! ## Section 1: Sylvester's Leading-Principal-Minor Criterion -/

/-- All leading principal minors `1 ≤ k ≤ m` of `H` are strictly positive. -/
def leadingPrincipalMinorsPos (H m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    positive (determinant (subMat (Syn.shift H) zero zero (succ (var 0)) (succ (var 0))) (succ (var 0))))

ipra_subst leadingPrincipalMinorsPos
  [subst_lt, subst_positive, subst_determinant, subst_subMat, PTm.subst_zero, PTm.subst_succ,
    Syn.subst_shift, Syn.shift_subst]

theorem leadingPrincipalMinorsPos_at {H m k : PTm n}
    (h : Γ ⊢[PRAAx] leadingPrincipalMinorsPos H m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] positive (determinant (subMat H zero zero (succ k) (succ k)) (succ k)) := by
  have he := h.allE k
  simp only [Fm.subst_imp, subst_lt, subst_positive, subst_determinant, subst_subMat, subst_zero',
    PTm.subst_succ, Syn.subst_var, Syn.inst_zero, subst_inst_shift] at he
  exact he.impE hk

theorem positive_determinant_of_positivePivots (H m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] positive (determinant H m) := by
  let H₁ := Syn.shift H; let m₁ := Syn.shift m
  let invFm : Fm PTm (n + 1) :=
    le (var 0) m₁ ⟶ positive (determinant (subMat H₁ zero zero (var 0) (var 0)) (var 0))
  have hAll : Γ ⊢[PRAAx] .all invFm := by
    ipra_binduct_all
    · dsimp only [invFm, H₁, m₁]
      simp only [Fm.subst_imp, subst_le, subst_positive, subst_determinant, subst_subMat,
        subst_zero', Syn.subst_var, Syn.inst_zero, subst_inst_shift]
      refine .impI ?_
      have hz := determinant_zero (Γ := le zero m :: Γ) (subMat H zero zero zero zero)
      exact positive_of_rationalEq (scalar_one_positive (Γ := le zero m :: Γ)) (rationalEq_symm hz)
    · dsimp only [invFm, H₁, m₁]
      simp only [Fm.subst_imp, subst_le, subst_positive, subst_determinant, subst_subMat,
        subst_zero', subst_repl_shift, PTm.subst_succ, Syn.subst_var]
      refine .impI ?_
      let t : PTm (n + 1) := var 0
      let Δ := le (succ t) m₁ :: invFm :: Γ.map Fm.shift
      have hSym₀ : (Γ.map Fm.shift) ⊢[PRAAx] symmetric H₁ m₁ := by
        simpa only [H₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hSym.shift
      have hPos₀ : (Γ.map Fm.shift) ⊢[PRAAx] positivePivots H₁ m₁ := by
        simpa only [H₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hPos.shift
      have ht_lt : Δ ⊢[PRAAx] lt t m₁ := Prf.hyp0
      have ht_le : Δ ⊢[PRAAx] le t m₁ := le_of_lt ht_lt
      have ht1_eq : Δ ⊢[PRAAx] t + one ≐ succ t := (succ_eq_add_one t).eqSymm
      have ht1_le : Δ ⊢[PRAAx] le (t + one) m₁ := le_congr ht1_eq.eqSymm (.eqRefl m₁) ht_lt
      let M := subMat H₁ zero zero (t + one) (t + one)
      have hMsym : Δ ⊢[PRAAx] symmetric M (t + one) :=
        symmetric_principal_subMat (r := zero) (k := t + one) (m := m₁)
          (le_congr (zero_add (t + one)).eqSymm (.eqRefl m₁) ht1_le) hSym₀.wk.wk
      have hMpos : Δ ⊢[PRAAx] positivePivots M (t + one) :=
        positivePivots_principal_subMat H₁ zero (t + one) m₁
          (le_congr (zero_add (t + one)).eqSymm (.eqRefl m₁) ht1_le) hSym₀.wk.wk hPos₀.wk.wk
      have hBdr := positivePivots_bordered_mpr M t one hMsym hMpos
      have hM11pos : Δ ⊢[PRAAx] positivePivots (subMat M zero zero t t) t := hBdr.andE₁
      have hSpos : Δ ⊢[PRAAx] positivePivots (blockSchur M t one) one := hBdr.andE₂
      have hM11eq : Δ ⊢[PRAAx] matEq (subMat M zero zero t t) (subMat H₁ zero zero t t) t t :=
        matEq_subMat_zero_nested H₁ (t + one) t (le_add_right t one)
      have hIH : Δ ⊢[PRAAx] positive (determinant (subMat H₁ zero zero t t) t) :=
        (Prf.hyp1 : Δ ⊢[PRAAx] invFm).impE ht_le
      have hM11detPos : Δ ⊢[PRAAx] positive (determinant (subMat M zero zero t t) t) :=
        positive_of_rationalEq hIH (rationalEq_symm (determinant_congr_matEq _ _ t hM11eq))
      have hM11nz : Δ ⊢[PRAAx] nonzero (determinant (subMat M zero zero t t) t) :=
        positive_nonzero hM11detPos
      have hS00pos : Δ ⊢[PRAAx] positive (cell (blockSchur M t one) zero zero) :=
        (positivePivots_one_iff (blockSchur M t one)).iffMp hSpos
      have hSdetPos : Δ ⊢[PRAAx] positive (determinant (blockSchur M t one) one) :=
        positive_of_rationalEq hS00pos (rationalEq_symm (determinant_one (blockSchur M t one)))
      have hMulPos : Δ ⊢[PRAAx] positive (multiply (determinant (subMat M zero zero t t) t)
          (determinant (blockSchur M t one) one)) :=
        positive_mul hM11detPos hSdetPos
      have hDetM : Δ ⊢[PRAAx] positive (determinant M (t + one)) :=
        positive_of_rationalEq hMulPos (rationalEq_symm (determinant_blockSchur M t one hM11nz))
      have hMeq : Δ ⊢[PRAAx] M ≐ subMat H₁ zero zero (succ t) (succ t) := by
        ipra_congr (subMat (var 0) zero zero (var 1) (var 1) : PTm 2) with [.eqRefl H₁, ht1_eq]
          using [subst_subMat, subst_zero']
      exact positive_congr (determinant_congr hMeq ht1_eq) hDetM
  have hm := hAll.allE m
  simp only [invFm, H₁, m₁, Fm.subst_imp, subst_le, subst_positive, subst_determinant,
    subst_subMat, subst_zero', Syn.subst_var, Syn.inst_zero, subst_inst_shift] at hm
  exact positive_of_rationalEq (hm.impE (le_refl m)) (determinant_congr_matEq _ _ m (subMat_full H m m))

theorem leadingPrincipalMinorsPos_of_positivePivots (H m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] leadingPrincipalMinorsPos H m := by
  unfold leadingPrincipalMinorsPos
  refine .allI (.impI ?_)
  let k : PTm (n + 1) := var 0
  let H₁ := Syn.shift H; let m₁ := Syn.shift m
  let Δ := lt k m₁ :: Γ.map Fm.shift
  have hk : Δ ⊢[PRAAx] le (zero + succ k) m₁ :=
    le_congr (zero_add (succ k)).eqSymm (.eqRefl m₁) Prf.hyp0
  have hSym₀ : (Γ.map Fm.shift) ⊢[PRAAx] symmetric H₁ m₁ := by
    simpa only [H₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hSym.shift
  have hPos₀ : (Γ.map Fm.shift) ⊢[PRAAx] positivePivots H₁ m₁ := by
    simpa only [H₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hPos.shift
  exact positive_determinant_of_positivePivots (subMat H₁ zero zero (succ k) (succ k)) (succ k)
    (symmetric_principal_subMat hk hSym₀.wk)
    (positivePivots_principal_subMat H₁ zero (succ k) m₁ hk hSym₀.wk hPos₀.wk)

theorem positivePivots_of_leadingPrincipalMinorsPos (H m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hLPM : Γ ⊢[PRAAx] leadingPrincipalMinorsPos H m) :
    Γ ⊢[PRAAx] positivePivots H m := by
  let H₁ := Syn.shift H; let m₁ := Syn.shift m
  let invFm : Fm PTm (n + 1) :=
    le (var 0) m₁ ⟶ positivePivots (subMat H₁ zero zero (var 0) (var 0)) (var 0)
  have hAll : Γ ⊢[PRAAx] .all invFm := by
    ipra_binduct_all
    · dsimp only [invFm, H₁, m₁]
      simp only [Fm.subst_imp, subst_le, subst_positivePivots, subst_subMat,
        subst_zero', Syn.subst_var, Syn.inst_zero, subst_inst_shift]
      refine .impI ?_
      exact positivePivots_zero (subMat H zero zero zero zero)
    · dsimp only [invFm, H₁, m₁]
      simp only [Fm.subst_imp, subst_le, subst_positivePivots, subst_subMat, subst_zero',
        subst_repl_shift, PTm.subst_succ, Syn.subst_var]
      refine .impI ?_
      let t : PTm (n + 1) := var 0
      let Δ := le (succ t) m₁ :: invFm :: Γ.map Fm.shift
      have hSym₀ : (Γ.map Fm.shift) ⊢[PRAAx] symmetric H₁ m₁ := by
        simpa only [H₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hSym.shift
      have hLPM₀ : (Γ.map Fm.shift) ⊢[PRAAx] leadingPrincipalMinorsPos H₁ m₁ := by
        simpa only [H₁, m₁, Fm.shift, Syn.shift, subst_leadingPrincipalMinorsPos] using hLPM.shift
      have ht_lt : Δ ⊢[PRAAx] lt t m₁ := Prf.hyp0
      have ht_le : Δ ⊢[PRAAx] le t m₁ := le_of_lt ht_lt
      have ht1_eq : Δ ⊢[PRAAx] t + one ≐ succ t := (succ_eq_add_one t).eqSymm
      have ht1_le : Δ ⊢[PRAAx] le (t + one) m₁ := le_congr ht1_eq.eqSymm (.eqRefl m₁) ht_lt
      let M := subMat H₁ zero zero (t + one) (t + one)
      have hMsym : Δ ⊢[PRAAx] symmetric M (t + one) :=
        symmetric_principal_subMat (r := zero) (k := t + one) (m := m₁)
          (le_congr (zero_add (t + one)).eqSymm (.eqRefl m₁) ht1_le) hSym₀.wk.wk
      have hM11eq : Δ ⊢[PRAAx] matEq (subMat M zero zero t t) (subMat H₁ zero zero t t) t t :=
        matEq_subMat_zero_nested H₁ (t + one) t (le_add_right t one)
      have hIH : Δ ⊢[PRAAx] positivePivots (subMat H₁ zero zero t t) t :=
        (Prf.hyp1 : Δ ⊢[PRAAx] invFm).impE ht_le
      have hM11pos : Δ ⊢[PRAAx] positivePivots (subMat M zero zero t t) t :=
        positivePivots_congr_matEq (matEq_symm hM11eq) hIH
      have hM11sym : Δ ⊢[PRAAx] symmetric (subMat M zero zero t t) t :=
        symmetric_principal_subMat (r := zero) (k := t) (m := t + one)
          (le_congr (zero_add t).eqSymm (.eqRefl (t + one)) (le_add_right t one)) hMsym
      have hM11detPos : Δ ⊢[PRAAx] positive (determinant (subMat M zero zero t t) t) :=
        positive_determinant_of_positivePivots (subMat M zero zero t t) t hM11sym hM11pos
      have hM11nz : Δ ⊢[PRAAx] nonzero (determinant (subMat M zero zero t t) t) :=
        positive_nonzero hM11detPos
      have hDetSucc : Δ ⊢[PRAAx] positive (determinant (subMat H₁ zero zero (succ t) (succ t)) (succ t)) :=
        leadingPrincipalMinorsPos_at hLPM₀.wk.wk ht_lt
      have hMeq : Δ ⊢[PRAAx] M ≐ subMat H₁ zero zero (succ t) (succ t) := by
        ipra_congr (subMat (var 0) zero zero (var 1) (var 1) : PTm 2) with [.eqRefl H₁, ht1_eq]
          using [subst_subMat, subst_zero']
      have hMdetPos : Δ ⊢[PRAAx] positive (determinant M (t + one)) :=
        positive_congr (determinant_congr hMeq.eqSymm ht1_eq.eqSymm) hDetSucc
      have hProdPos : Δ ⊢[PRAAx] positive (multiply (determinant (subMat M zero zero t t) t)
          (determinant (blockSchur M t one) one)) :=
        positive_of_rationalEq hMdetPos (determinant_blockSchur M t one hM11nz)
      have hSdetPos : Δ ⊢[PRAAx] positive (determinant (blockSchur M t one) one) :=
        positive_right_of_mul_pos hProdPos hM11detPos
      have hS00pos : Δ ⊢[PRAAx] positive (cell (blockSchur M t one) zero zero) :=
        positive_of_rationalEq hSdetPos (determinant_one (blockSchur M t one))
      have hSpos : Δ ⊢[PRAAx] positivePivots (blockSchur M t one) one :=
        (positivePivots_one_iff (blockSchur M t one)).iffMpr hS00pos
      have hMpos := positivePivots_bordered_mp M t one hMsym hM11pos hSpos
      exact positivePivots_congr hMeq ht1_eq hMpos
  have hm := hAll.allE m
  simp only [invFm, H₁, m₁, Fm.subst_imp, subst_le, subst_positivePivots, subst_subMat,
    subst_zero', Syn.subst_var, Syn.inst_zero, subst_inst_shift] at hm
  exact positivePivots_congr_matEq (subMat_full H m m) (hm.impE (le_refl m))

theorem sylvester_iff (H m : PTm n) (hSym : Γ ⊢[PRAAx] symmetric H m) :
    Γ ⊢[PRAAx] Fm.iff (positivePivots H m) (leadingPrincipalMinorsPos H m) :=
  .andI
    (.impI (leadingPrincipalMinorsPos_of_positivePivots H m hSym.wk Prf.hyp0))
    (.impI (positivePivots_of_leadingPrincipalMinorsPos H m hSym.wk Prf.hyp0))

theorem sylvester_posDef_iff (H m : PTm n) (hSym : Γ ⊢[PRAAx] symmetric H m) :
    Γ ⊢[PRAAx] Fm.iff (posDef H m) (leadingPrincipalMinorsPos H m) :=
  (posDef_iff_positivePivots H m hSym).iffTrans (sylvester_iff H m hSym)

/-! ## Section 2: Rational Loewner Partial Order Calculus -/

theorem loewnerLe_refl (A m : PTm n) : Γ ⊢[PRAAx] loewnerLe A A m := by
  unfold loewnerLe
  exact .allI (reflexive _)

theorem loewnerLe_trans {A B C m : PTm n}
    (hAB : Γ ⊢[PRAAx] loewnerLe A B m) (hBC : Γ ⊢[PRAAx] loewnerLe B C m) :
    Γ ⊢[PRAAx] loewnerLe A C m := by
  unfold loewnerLe
  exact .allI (transitive (loewnerLe_at (loewnerLe_shift hAB)) (loewnerLe_at (loewnerLe_shift hBC)))

theorem loewnerLe_congr_matEq {A A' B B' m : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' m m) (hB : Γ ⊢[PRAAx] matEq B B' m m)
    (hLe : Γ ⊢[PRAAx] loewnerLe A B m) :
    Γ ⊢[PRAAx] loewnerLe A' B' m := by
  unfold loewnerLe
  refine .allI ?_
  let A₁ := Syn.shift A; let A₁' := Syn.shift A'
  let B₁ := Syn.shift B; let B₁' := Syn.shift B'; let m₁ := Syn.shift m
  have hA₁ : (Γ.map Fm.shift) ⊢[PRAAx] matEq A₁ A₁' m₁ m₁ := by
    simpa only [A₁, A₁', m₁, Fm.shift, Syn.shift, subst_matEq] using hA.shift
  have hB₁ : (Γ.map Fm.shift) ⊢[PRAAx] matEq B₁ B₁' m₁ m₁ := by
    simpa only [B₁, B₁', m₁, Fm.shift, Syn.shift, subst_matEq] using hB.shift
  exact rationalLE_of_rationalEq (quadForm_congr_matEq hA₁) (quadForm_congr_matEq hB₁)
    (loewnerLe_at (loewnerLe_shift hLe))

theorem loewnerLe_iff_posSemiDef_matSub (A B m : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (loewnerLe A B m) (posSemiDef (matSub B A m m) m) := by
  refine .andI (.impI ?_) (.impI ?_)
  · refine .allI ?_
    let A₁ := Syn.shift A; let B₁ := Syn.shift B; let m₁ := Syn.shift m
    have hLe₁ := loewnerLe_at (v := var 0) (loewnerLe_shift (Prf.hyp0 : (loewnerLe A B m :: Γ) ⊢[PRAAx] loewnerLe A B m))
    have hSub : ((loewnerLe A B m :: Γ).map Fm.shift) ⊢[PRAAx]
        rationalLE scalarZero (subtract (quadForm B₁ (var 0) m₁) (quadForm A₁ (var 0) m₁)) :=
      (rationalLE_iff_zero_le_subtract _ _).iffMp hLe₁
    have hQ : ((loewnerLe A B m :: Γ).map Fm.shift) ⊢[PRAAx] _ := quadForm_matSub_metric B₁ A₁ (var 0) m₁
    simpa only [A₁, B₁, m₁, Fm.shift, Syn.shift, subst_matSub] using
      rationalLE_of_rationalEq_right (rationalEq_symm hQ) hSub
  · refine .allI ?_
    let A₁ := Syn.shift A; let B₁ := Syn.shift B; let m₁ := Syn.shift m
    have hPSD₁ : ((posSemiDef (matSub B A m m) m :: Γ).map Fm.shift) ⊢[PRAAx]
        posSemiDef (matSub B₁ A₁ m₁ m₁) m₁ := by
      simpa only [A₁, B₁, m₁, Fm.shift, Syn.shift, subst_posSemiDef, subst_matSub] using
        (Prf.hyp0 : (posSemiDef (matSub B A m m) m :: Γ) ⊢[PRAAx] posSemiDef (matSub B A m m) m).shift
    have hQ : ((posSemiDef (matSub B A m m) m :: Γ).map Fm.shift) ⊢[PRAAx] _ :=
      quadForm_matSub_metric B₁ A₁ (var 0) m₁
    have hSub : ((posSemiDef (matSub B A m m) m :: Γ).map Fm.shift) ⊢[PRAAx]
        rationalLE scalarZero (subtract (quadForm B₁ (var 0) m₁) (quadForm A₁ (var 0) m₁)) :=
      rationalLE_of_rationalEq_right hQ (posSemiDef_at (v := var 0) hPSD₁)
    exact (rationalLE_iff_zero_le_subtract _ _).iffMpr hSub

theorem loewnerLe_scaleMat (c A B m : PTm n)
    (hc : Γ ⊢[PRAAx] rationalLE scalarZero c) (hLe : Γ ⊢[PRAAx] loewnerLe A B m) :
    Γ ⊢[PRAAx] loewnerLe (scaleMat c A m m) (scaleMat c B m m) m := by
  unfold loewnerLe
  refine .allI ?_
  let c₁ := Syn.shift c; let A₁ := Syn.shift A; let B₁ := Syn.shift B; let m₁ := Syn.shift m
  have hc₁ : (Γ.map Fm.shift) ⊢[PRAAx] rationalLE scalarZero c₁ := by
    simpa only [c₁, Fm.shift, Syn.shift, subst_rationalLE, subst_scalarZero] using hc.shift
  have hLe₁ := loewnerLe_at (v := var 0) (loewnerLe_shift hLe)
  have hMul : (Γ.map Fm.shift) ⊢[PRAAx] rationalLE (multiply c₁ (quadForm A₁ (var 0) m₁))
      (multiply c₁ (quadForm B₁ (var 0) m₁)) :=
    rationalLE_congr (multiply_commutative (quadForm A₁ (var 0) m₁) c₁)
      (multiply_commutative (quadForm B₁ (var 0) m₁) c₁)
      (multiply_monotone_right _ _ c₁ (nonneg_num_of_rationalLE_zero hc₁) hLe₁)
  simpa only [c₁, A₁, B₁, m₁, Syn.shift, subst_scaleMat] using
    rationalLE_of_rationalEq (rationalEq_symm (quadForm_scaleMat c₁ A₁ (var 0) m₁))
      (rationalEq_symm (quadForm_scaleMat c₁ B₁ (var 0) m₁)) hMul

theorem loewnerLe_add {A₁ B₁ A₂ B₂ m : PTm n}
    (h1 : Γ ⊢[PRAAx] loewnerLe A₁ B₁ m) (h2 : Γ ⊢[PRAAx] loewnerLe A₂ B₂ m) :
    Γ ⊢[PRAAx] loewnerLe (matAdd A₁ A₂ m m) (matAdd B₁ B₂ m m) m := by
  unfold loewnerLe
  refine .allI ?_
  let A₁' := Syn.shift A₁; let B₁' := Syn.shift B₁
  let A₂' := Syn.shift A₂; let B₂' := Syn.shift B₂; let m' := Syn.shift m
  have hSum := rationalLE_add_nonneg (loewnerLe_at (v := var 0) (loewnerLe_shift h1))
    (loewnerLe_at (v := var 0) (loewnerLe_shift h2))
  simpa only [A₁', B₁', A₂', B₂', m', Syn.shift, subst_matAdd] using
    rationalLE_of_rationalEq (rationalEq_symm (quadForm_matAdd_metric A₁' A₂' (var 0) m'))
      (rationalEq_symm (quadForm_matAdd_metric B₁' B₂' (var 0) m')) hSum

theorem loewnerLe_metricGram (A B V m u : PTm n)
    (hLe : Γ ⊢[PRAAx] loewnerLe A B m) :
    Γ ⊢[PRAAx] loewnerLe (metricGram A V m u) (metricGram B V m u) u := by
  unfold loewnerLe
  refine .allI ?_
  let A₁ := Syn.shift A; let B₁ := Syn.shift B
  let V₁ := Syn.shift V; let m₁ := Syn.shift m; let u₁ := Syn.shift u
  have hLe₁ : (Γ.map Fm.shift) ⊢[PRAAx] loewnerLe A₁ B₁ m₁ := by
    simpa only [A₁, B₁, m₁, Fm.shift, Syn.shift, subst_loewnerLe] using hLe.shift
  have hAt := loewnerLe_at (v := matMul V₁ (var 0) m₁ u₁ one) hLe₁
  simpa only [A₁, B₁, V₁, m₁, u₁, Syn.shift, subst_metricGram] using
    rationalLE_of_rationalEq (rationalEq_symm (quadForm_metricGram A₁ V₁ (var 0) m₁ u₁))
      (rationalEq_symm (quadForm_metricGram B₁ V₁ (var 0) m₁ u₁)) hAt

private def principalVec (r k m y : PTm n) : PTm n :=
  let tail := PTm.monus m (r + k)
  vcatMat (zeroMat r one) (vcatMat y (zeroMat tail one) k tail one) r (k + tail) one

private theorem quadForm_principalVec (M y r k m : PTm n) (hrk : Γ ⊢[PRAAx] le (r + k) m) :
    Γ ⊢[PRAAx] rationalEq (quadForm M (principalVec r k m y) m) (quadForm (subMat M r r k k) y k) := by
  let tail := PTm.monus m (r + k)
  let wMid := vcatMat y (zeroMat tail one) k tail one
  have hm_eq : Γ ⊢[PRAAx] r + (k + tail) ≐ m :=
    (add_assoc r k tail).eqSymm.eqTrans (eq_add_of_le hrk).eqSymm
  have q1 := rationalEq_of_eq (quadForm_congr_dim (H := M) (u := principalVec r k m y) hm_eq.eqSymm)
  have q2 : Γ ⊢[PRAAx] rationalEq (quadForm M (principalVec r k m y) (r + (k + tail)))
      (quadForm (subMat M r r (k + tail) (k + tail)) wMid (k + tail)) :=
    quadForm_vcat_zero_top M wMid r (k + tail)
  have q3 : Γ ⊢[PRAAx] rationalEq (quadForm (subMat M r r (k + tail) (k + tail)) wMid (k + tail))
      (quadForm (subMat (subMat M r r (k + tail) (k + tail)) zero zero k k) y k) :=
    quadForm_vcat_zero_bot (subMat M r r (k + tail) (k + tail)) y k tail
  have hSub : Γ ⊢[PRAAx] matEq (subMat (subMat M r r (k + tail) (k + tail)) zero zero k k)
      (subMat M r r k k) k k := by
    refine matEq_intro _ _ k k ?_
    let M₂ := Syn.shift (Syn.shift M); let r₂ := Syn.shift (Syn.shift r)
    let k₂ := Syn.shift (Syn.shift k); let t₂ := Syn.shift (Syn.shift tail)
    let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
    let Δ := lt j k₂ :: lt i k₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hi : Δ ⊢[PRAAx] lt i k₂ := Prf.hyp1
    have hj : Δ ⊢[PRAAx] lt j k₂ := Prf.hyp0
    have hikt : Δ ⊢[PRAAx] lt i (k₂ + t₂) := le_trans hi (le_add_right k₂ t₂)
    have hjkt : Δ ⊢[PRAAx] lt j (k₂ + t₂) := le_trans hj (le_add_right k₂ t₂)
    have e1 : Δ ⊢[PRAAx] _ := subMat_zero_at (subMat M₂ r₂ r₂ (k₂ + t₂) (k₂ + t₂)) k₂ k₂ i j hi hj
    have e2 : Δ ⊢[PRAAx] _ := subMat_at M₂ r₂ r₂ (k₂ + t₂) (k₂ + t₂) i j hikt hjkt
    have e3 : Δ ⊢[PRAAx] _ := subMat_at M₂ r₂ r₂ k₂ k₂ i j hi hj
    simpa only [Δ, M₂, r₂, k₂, t₂, i, j, Syn.shift, subst_subMat, subst_zero', PTm.subst_add] using
      rationalEq_of_eq ((e1.eqTrans e2).eqTrans e3.eqSymm)
  exact ipra_chain rationalEq_trans [q1, q2, q3, quadForm_congr_matEq hSub]

theorem loewnerLe_principal_subMat (A B r k m : PTm n)
    (hrk : Γ ⊢[PRAAx] le (r + k) m) (hLe : Γ ⊢[PRAAx] loewnerLe A B m) :
    Γ ⊢[PRAAx] loewnerLe (subMat A r r k k) (subMat B r r k k) k := by
  unfold loewnerLe
  refine .allI ?_
  let A₁ := Syn.shift A; let B₁ := Syn.shift B
  let r₁ := Syn.shift r; let k₁ := Syn.shift k; let m₁ := Syn.shift m
  have hrk₁ : (Γ.map Fm.shift) ⊢[PRAAx] le (r₁ + k₁) m₁ := by
    simpa only [r₁, k₁, m₁, Fm.shift, Syn.shift, subst_le, PTm.subst_add] using hrk.shift
  have hLe₁ : (Γ.map Fm.shift) ⊢[PRAAx] loewnerLe A₁ B₁ m₁ := by
    simpa only [A₁, B₁, m₁, Fm.shift, Syn.shift, subst_loewnerLe] using hLe.shift
  have qA := quadForm_principalVec A₁ (var 0) r₁ k₁ m₁ hrk₁
  have qB := quadForm_principalVec B₁ (var 0) r₁ k₁ m₁ hrk₁
  have hAt := loewnerLe_at (v := principalVec r₁ k₁ m₁ (var 0)) hLe₁
  simpa only [A₁, B₁, r₁, k₁, Syn.shift, subst_subMat] using
    rationalLE_of_rationalEq qA qB hAt

theorem positivePivots_of_loewnerLe (A B m : PTm n)
    (hAsym : Γ ⊢[PRAAx] symmetric A m) (hBsym : Γ ⊢[PRAAx] symmetric B m)
    (hApos : Γ ⊢[PRAAx] positivePivots A m) (hLe : Γ ⊢[PRAAx] loewnerLe A B m) :
    Γ ⊢[PRAAx] positivePivots B m := by
  have hApd := posDef_of_positivePivots A m hAsym hApos
  have hBpd : Γ ⊢[PRAAx] posDef B m := by
    unfold posDef
    refine .allI ?_
    refine .orE (posDef_at (posDef_shift hApd) (v := var 0)) (.orI₁ Prf.hyp0) ?_
    have hLe₁ := loewnerLe_at (loewnerLe_shift hLe) (v := var 0)
    exact .orI₂ (positive_of_le_pos Prf.hyp0 hLe₁.wk)
  exact positivePivots_of_posDef B m hBsym hBpd

private theorem metricGram_schur_term (M p q : PTm n) (hSym : Γ ⊢[PRAAx] symmetric M (p + q)) :
    let X := ratInv (subMat M zero zero p p) p
    let V := subMat M zero p p q
    Γ ⊢[PRAAx] matEq (metricGram X V p q)
      (matMul (matMul (subMat M p zero q p) X q p p) V q p q) q q := by
  intro X V
  exact matMul_congr_left V q p q
    (matMul_congr_left X q p p (matEq_symm (subMat_bot_left_eq_transpose hSym)))

theorem symmetric_blockSchur (M p q : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q))
    (h11nz : Γ ⊢[PRAAx] nonzero (determinant (subMat M zero zero p p) p)) :
    Γ ⊢[PRAAx] symmetric (blockSchur M p q) q := by
  let M₁₁ := subMat M zero zero p p
  let M₁₂ := subMat M zero p p q
  let M₂₂ := subMat M p p q q
  have hM11sym : Γ ⊢[PRAAx] symmetric M₁₁ p :=
    symmetric_principal_subMat (le_congr (zero_add p).eqSymm (.eqRefl _) (le_add_right p q)) hSym
  have hM22sym : Γ ⊢[PRAAx] symmetric M₂₂ q :=
    symmetric_principal_subMat (le_refl (p + q)) hSym
  have hInv := ratInv_symmetric M₁₁ p hM11sym h11nz
  exact symmetric_matSub M₂₂ _ q hM22sym
    (symmetric_congr_matEq (metricGram_schur_term M p q hSym)
      (metricGram_symmetric (ratInv M₁₁ p) M₁₂ p q hInv))

theorem loewnerLe_blockSchur (A B p q : PTm n)
    (hAsym : Γ ⊢[PRAAx] symmetric A (p + q)) (hBsym : Γ ⊢[PRAAx] symmetric B (p + q))
    (hA11pos : Γ ⊢[PRAAx] positivePivots (subMat A zero zero p p) p)
    (hLe : Γ ⊢[PRAAx] loewnerLe A B (p + q)) :
    Γ ⊢[PRAAx] loewnerLe (blockSchur A p q) (blockSchur B p q) q := by
  have hp_le : Γ ⊢[PRAAx] le (zero + p) (p + q) :=
    le_congr (zero_add p).eqSymm (.eqRefl _) (le_add_right p q)
  have hA11sym : Γ ⊢[PRAAx] symmetric (subMat A zero zero p p) p := symmetric_principal_subMat hp_le hAsym
  have hB11sym : Γ ⊢[PRAAx] symmetric (subMat B zero zero p p) p := symmetric_principal_subMat hp_le hBsym
  have h11le : Γ ⊢[PRAAx] loewnerLe (subMat A zero zero p p) (subMat B zero zero p p) p :=
    loewnerLe_principal_subMat A B zero p (p + q) hp_le hLe
  have hB11pos := positivePivots_of_loewnerLe (subMat A zero zero p p) (subMat B zero zero p p) p
    hA11sym hB11sym hA11pos h11le
  have hA11nz := symmetric_positive_nonzero (subMat A zero zero p p) p hA11sym hA11pos
  have hB11nz := symmetric_positive_nonzero (subMat B zero zero p p) p hB11sym hB11pos
  unfold loewnerLe
  refine .allI ?_
  let y : PTm (n + 1) := var 0
  let A₁ := Syn.shift A; let B₁ := Syn.shift B; let p₁ := Syn.shift p; let q₁ := Syn.shift q
  have hAsym₁ : (Γ.map Fm.shift) ⊢[PRAAx] symmetric A₁ (p₁ + q₁) := by
    simpa only [A₁, p₁, q₁, Fm.shift, Syn.shift, subst_symmetric, PTm.subst_add] using hAsym.shift
  have hBsym₁ : (Γ.map Fm.shift) ⊢[PRAAx] symmetric B₁ (p₁ + q₁) := by
    simpa only [B₁, p₁, q₁, Fm.shift, Syn.shift, subst_symmetric, PTm.subst_add] using hBsym.shift
  have hA11pos₁ : (Γ.map Fm.shift) ⊢[PRAAx] positivePivots (subMat A₁ zero zero p₁ p₁) p₁ := by
    simpa only [A₁, p₁, Fm.shift, Syn.shift, subst_positivePivots, subst_subMat, subst_zero']
      using hA11pos.shift
  have hA11sym₁ : (Γ.map Fm.shift) ⊢[PRAAx] symmetric (subMat A₁ zero zero p₁ p₁) p₁ :=
    symmetric_principal_subMat (le_congr (zero_add p₁).eqSymm (.eqRefl _) (le_add_right p₁ q₁))
      hAsym₁
  have hA11nz₁ : (Γ.map Fm.shift) ⊢[PRAAx] nonzero (determinant (subMat A₁ zero zero p₁ p₁) p₁) := by
    simpa only [A₁, p₁, Fm.shift, Syn.shift, subst_nonzero, subst_determinant, subst_subMat, subst_zero']
      using hA11nz.shift
  have hB11nz₁ : (Γ.map Fm.shift) ⊢[PRAAx] nonzero (determinant (subMat B₁ zero zero p₁ p₁) p₁) := by
    simpa only [B₁, p₁, Fm.shift, Syn.shift, subst_nonzero, subst_determinant, subst_subMat, subst_zero']
      using hB11nz.shift
  have hLe₁ : (Γ.map Fm.shift) ⊢[PRAAx] loewnerLe A₁ B₁ (p₁ + q₁) := by
    simpa only [A₁, B₁, p₁, q₁, Fm.shift, Syn.shift, subst_loewnerLe, PTm.subst_add] using hLe.shift
  let KB := matMul (ratInv (subMat B₁ zero zero p₁ p₁) p₁) (subMat B₁ zero p₁ p₁ q₁) p₁ p₁ q₁
  let x := matNeg (matMul KB y p₁ q₁ one) p₁ one
  let z := vcatMat x y p₁ q₁ one
  have hSplitA := quadForm_schur_split A₁ x y p₁ q₁ hAsym₁ hA11nz₁
  have hLiftB : (Γ.map Fm.shift) ⊢[PRAAx] rationalEq (quadForm B₁ z (p₁ + q₁))
      (quadForm (blockSchur B₁ p₁ q₁) y q₁) :=
    quadForm_schurLift B₁ p₁ q₁ y hBsym₁ hB11nz₁
  have hNonneg := quadForm_nonneg (subMat A₁ zero zero p₁ p₁) (schurShiftVec A₁ p₁ q₁ x y) p₁
    hA11sym₁ hA11pos₁
  have hQuadALe : (Γ.map Fm.shift) ⊢[PRAAx]
      rationalLE (quadForm (blockSchur A₁ p₁ q₁) y q₁) (quadForm A₁ z (p₁ + q₁)) := by
    have hAddLe := rationalLE_add_nonneg hNonneg (reflexive (quadForm (blockSchur A₁ p₁ q₁) y q₁))
    have h0 : (Γ.map Fm.shift) ⊢[PRAAx] rationalEq (add scalarZero (quadForm (blockSchur A₁ p₁ q₁) y q₁))
        (quadForm (blockSchur A₁ p₁ q₁) y q₁) :=
      rationalEq_trans (rationalEq_of_eq (add_zero_left _)) (rationalEq_recode _)
    exact rationalLE_of_rationalEq h0 (rationalEq_symm hSplitA) hAddLe
  have hRes := transitive hQuadALe (rationalLE_of_rationalEq_right hLiftB (loewnerLe_at (v := z) hLe₁))
  simpa only [A₁, B₁, p₁, q₁, y, Syn.shift, subst_blockSchur] using hRes

private theorem symmetric_congr_dim {A m₁ m₂ : PTm n}
    (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) (hSym : Γ ⊢[PRAAx] symmetric A m₁) :
    Γ ⊢[PRAAx] symmetric A m₂ := by
  refine symmetric_of_matEq_transpose (matEq_intro _ _ m₂ m₂ ?_)
  let A₂ := Syn.shift (Syn.shift A)
  let m₁₂ := Syn.shift (Syn.shift m₁); let m₂₂ := Syn.shift (Syn.shift m₂)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c m₂₂ :: lt r m₂₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hm₂ : Δ ⊢[PRAAx] m₂₂ ≐ m₁₂ := by
    simpa only [Δ, m₁₂, m₂₂, List.map_map, Function.comp_apply, Fm.shift, Syn.shift, Fm.subst_eq]
      using hm.eqSymm.shift.shift.wk.wk
  have hSym₂ : Δ ⊢[PRAAx] symmetric A₂ m₁₂ := by
    simpa only [Δ, A₂, m₁₂, List.map_map, Function.comp_apply, Fm.shift, Syn.shift, subst_symmetric]
      using hSym.shift.shift.wk.wk
  have hr₁ : Δ ⊢[PRAAx] lt r m₁₂ := le_congr (.eqRefl (succ r)) hm₂ Prf.hyp1
  have hc₁ : Δ ⊢[PRAAx] lt c m₁₂ := le_congr (.eqRefl (succ c)) hm₂ Prf.hyp0
  have hTr : Δ ⊢[PRAAx] cell (transpose A₂ m₂₂ m₂₂) r c ≐ cell A₂ c r :=
    GaussianRationalRowIndependence.transpose_lookup A₂ m₂₂ m₂₂ r c Prf.hyp1 Prf.hyp0
  simpa only [Δ, A₂, m₂₂, r, c, Syn.shift, subst_transpose] using
    rationalEq_trans (rationalEq_of_eq hTr) (symmetric_at hSym₂ hc₁ hr₁)

theorem loewnerLe_pivot_le (A B m k : PTm n)
    (hk : Γ ⊢[PRAAx] lt k m)
    (hAsym : Γ ⊢[PRAAx] symmetric A m) (hBsym : Γ ⊢[PRAAx] symmetric B m)
    (hApos : Γ ⊢[PRAAx] positivePivots A m) (hLe : Γ ⊢[PRAAx] loewnerLe A B m) :
    Γ ⊢[PRAAx] rationalLE (pivot A m k) (pivot B m k) := by
  let q := PTm.monus m k
  have hq_pos : Γ ⊢[PRAAx] lt zero q := Common.one_le_monus_of_lt k m hk
  have hm_eq : Γ ⊢[PRAAx] k + q ≐ m := (eq_add_of_le (le_of_lt hk)).eqSymm
  have hAsym' : Γ ⊢[PRAAx] symmetric A (k + q) := symmetric_congr_dim hm_eq.eqSymm hAsym
  have hBsym' : Γ ⊢[PRAAx] symmetric B (k + q) := symmetric_congr_dim hm_eq.eqSymm hBsym
  have hLe' : Γ ⊢[PRAAx] loewnerLe A B (k + q) := by
    unfold loewnerLe
    refine .allI ?_
    have hm₁ : (Γ.map Fm.shift) ⊢[PRAAx] Syn.shift m ≐ Syn.shift (k + q) := by
      simpa only [Fm.shift, Syn.shift, Fm.subst_eq] using hm_eq.eqSymm.shift
    exact rationalLE_congr
      (quadForm_congr_dim (H := Syn.shift A) (u := var 0) hm₁)
      (quadForm_congr_dim (H := Syn.shift B) (u := var 0) hm₁)
      (loewnerLe_at (v := var 0) (loewnerLe_shift hLe))
  have hA11pos := positivePivots_principal_subMat A zero k m
    (le_congr (zero_add k).eqSymm (.eqRefl m) (le_of_lt hk)) hAsym hApos
  have hBpos := positivePivots_of_loewnerLe A B m hAsym hBsym hApos hLe
  have hB11pos := positivePivots_principal_subMat B zero k m
    (le_congr (zero_add k).eqSymm (.eqRefl m) (le_of_lt hk)) hBsym hBpos
  have hSchurLe := loewnerLe_blockSchur A B k q hAsym' hBsym' hA11pos hLe'
  let e₀ : PTm n := stdBasisVec q zero
  have hQle := loewnerLe_at (v := e₀) hSchurLe
  have hQA := quadForm_stdBasisVec (blockSchur A k q) q zero hq_pos
  have hQB := quadForm_stdBasisVec (blockSchur B k q) q zero hq_pos
  have hResA : Γ ⊢[PRAAx] matEq (subMat (residual A (k + q) k) k k q q) (blockSchur A k q) q q :=
    subMat_residual_eq_blockSchur A k q hAsym' hA11pos
  have hResB : Γ ⊢[PRAAx] matEq (subMat (residual B (k + q) k) k k q q) (blockSchur B k q) q q :=
    subMat_residual_eq_blockSchur B k q hBsym' hB11pos
  have hPivA : Γ ⊢[PRAAx] rationalEq (cell (blockSchur A k q) zero zero) (pivot A m k) := by
    have c1 := matEq_at (matEq_symm hResA) hq_pos hq_pos
    have c2 := subMat_at (residual A (k + q) k) k k q q zero zero hq_pos hq_pos
    have c3 := cell_congr (residual_congr (.eqRefl A) hm_eq (.eqRefl k)) (add_zero k) (add_zero k)
    exact rationalEq_trans c1 (rationalEq_of_eq (c2.eqTrans c3))
  have hPivB : Γ ⊢[PRAAx] rationalEq (cell (blockSchur B k q) zero zero) (pivot B m k) := by
    have c1 := matEq_at (matEq_symm hResB) hq_pos hq_pos
    have c2 := subMat_at (residual B (k + q) k) k k q q zero zero hq_pos hq_pos
    have c3 := cell_congr (residual_congr (.eqRefl B) hm_eq (.eqRefl k)) (add_zero k) (add_zero k)
    exact rationalEq_trans c1 (rationalEq_of_eq (c2.eqTrans c3))
  exact rationalLE_of_rationalEq (rationalEq_trans hQA hPivA) (rationalEq_trans hQB hPivB) hQle

theorem loewnerLe_determinant_le (A B m : PTm n)
    (hAsym : Γ ⊢[PRAAx] symmetric A m) (hBsym : Γ ⊢[PRAAx] symmetric B m)
    (hApos : Γ ⊢[PRAAx] positivePivots A m) (hLe : Γ ⊢[PRAAx] loewnerLe A B m) :
    Γ ⊢[PRAAx] rationalLE (determinant A m) (determinant B m) := by
  let A₁ := Syn.shift A; let B₁ := Syn.shift B; let m₁ := Syn.shift m
  let invFm : Fm PTm (n + 1) :=
    le (var 0) m₁ ⟶
      rationalLE (determinant (subMat A₁ zero zero (var 0) (var 0)) (var 0))
        (determinant (subMat B₁ zero zero (var 0) (var 0)) (var 0))
  have hAll : Γ ⊢[PRAAx] .all invFm := by
    ipra_binduct_all
    · dsimp only [invFm, A₁, B₁, m₁]
      simp only [Fm.subst_imp, subst_le, subst_rationalLE, subst_determinant,
        subst_subMat, subst_zero', Syn.subst_var, Syn.inst_zero, subst_inst_shift]
      refine .impI ?_
      have hzA := determinant_zero (Γ := le zero m :: Γ) (subMat A zero zero zero zero)
      have hzB := determinant_zero (Γ := le zero m :: Γ) (subMat B zero zero zero zero)
      exact rationalLE_of_rationalEq (rationalEq_symm hzA) (rationalEq_symm hzB) (reflexive scalarOne)
    · dsimp only [invFm, A₁, B₁, m₁]
      simp only [Fm.subst_imp, subst_le, subst_rationalLE, subst_determinant,
        subst_subMat, subst_zero', subst_repl_shift, PTm.subst_succ, Syn.subst_var]
      refine .impI ?_
      let t : PTm (n + 1) := var 0
      let Δ := le (succ t) m₁ :: invFm :: Γ.map Fm.shift
      have hAsym₀ : (Γ.map Fm.shift) ⊢[PRAAx] symmetric A₁ m₁ := by
        simpa only [A₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hAsym.shift
      have hBsym₀ : (Γ.map Fm.shift) ⊢[PRAAx] symmetric B₁ m₁ := by
        simpa only [B₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hBsym.shift
      have hApos₀ : (Γ.map Fm.shift) ⊢[PRAAx] positivePivots A₁ m₁ := by
        simpa only [A₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hApos.shift
      have hLe₀ : (Γ.map Fm.shift) ⊢[PRAAx] loewnerLe A₁ B₁ m₁ := by
        simpa only [A₁, B₁, m₁, Fm.shift, Syn.shift, subst_loewnerLe] using hLe.shift
      have ht_lt : Δ ⊢[PRAAx] lt t m₁ := Prf.hyp0
      have ht_le : Δ ⊢[PRAAx] le t m₁ := le_of_lt ht_lt
      have ht1_eq : Δ ⊢[PRAAx] t + one ≐ succ t := (succ_eq_add_one t).eqSymm
      have ht1_le : Δ ⊢[PRAAx] le (zero + (t + one)) m₁ :=
        le_congr (ht1_eq.eqSymm.eqTrans (zero_add (t + one)).eqSymm) (.eqRefl m₁) ht_lt
      let At := subMat A₁ zero zero (t + one) (t + one)
      let Bt := subMat B₁ zero zero (t + one) (t + one)
      have hAtsym : Δ ⊢[PRAAx] symmetric At (t + one) := symmetric_principal_subMat ht1_le hAsym₀.wk.wk
      have hBtsym : Δ ⊢[PRAAx] symmetric Bt (t + one) := symmetric_principal_subMat ht1_le hBsym₀.wk.wk
      have hAtpos : Δ ⊢[PRAAx] positivePivots At (t + one) :=
        positivePivots_principal_subMat A₁ zero (t + one) m₁ ht1_le hAsym₀.wk.wk hApos₀.wk.wk
      have hLe_t : Δ ⊢[PRAAx] loewnerLe At Bt (t + one) :=
        loewnerLe_principal_subMat A₁ B₁ zero (t + one) m₁ ht1_le hLe₀.wk.wk
      have hBtpos := positivePivots_of_loewnerLe At Bt (t + one) hAtsym hBtsym hAtpos hLe_t
      have hA11eq : Δ ⊢[PRAAx] _ := matEq_subMat_zero_nested A₁ (t + one) t (le_add_right t one)
      have hB11eq : Δ ⊢[PRAAx] _ := matEq_subMat_zero_nested B₁ (t + one) t (le_add_right t one)
      have hp_le : Δ ⊢[PRAAx] le (zero + t) (t + one) :=
        le_congr (zero_add t).eqSymm (.eqRefl _) (le_add_right t one)
      have hA11sym : Δ ⊢[PRAAx] symmetric (subMat At zero zero t t) t := symmetric_principal_subMat hp_le hAtsym
      have hB11sym : Δ ⊢[PRAAx] symmetric (subMat Bt zero zero t t) t := symmetric_principal_subMat hp_le hBtsym
      have hA11pos : Δ ⊢[PRAAx] positivePivots (subMat At zero zero t t) t :=
        positivePivots_principal_subMat At zero t (t + one) hp_le hAtsym hAtpos
      have hB11pos : Δ ⊢[PRAAx] positivePivots (subMat Bt zero zero t t) t :=
        positivePivots_principal_subMat Bt zero t (t + one) hp_le hBtsym hBtpos
      have hA11detPos := positive_determinant_of_positivePivots _ t hA11sym hA11pos
      have hB11detPos := positive_determinant_of_positivePivots _ t hB11sym hB11pos
      have hA11nz := positive_nonzero hA11detPos
      have hB11nz := positive_nonzero hB11detPos
      have hIH : Δ ⊢[PRAAx] rationalLE (determinant (subMat A₁ zero zero t t) t)
          (determinant (subMat B₁ zero zero t t) t) := (Prf.hyp1 : Δ ⊢[PRAAx] invFm).impE ht_le
      have h11le : Δ ⊢[PRAAx] rationalLE (determinant (subMat At zero zero t t) t)
          (determinant (subMat Bt zero zero t t) t) :=
        rationalLE_of_rationalEq (determinant_congr_matEq _ _ t (matEq_symm hA11eq))
          (determinant_congr_matEq _ _ t (matEq_symm hB11eq)) hIH
      have hSpos := (positivePivots_bordered_mpr At t one hAtsym hAtpos).andE₂
      have hSA00pos : Δ ⊢[PRAAx] positive (cell (blockSchur At t one) zero zero) :=
        (positivePivots_one_iff (blockSchur At t one)).iffMp hSpos
      have hSApos : Δ ⊢[PRAAx] positive (determinant (blockSchur At t one) one) :=
        positive_of_rationalEq hSA00pos (rationalEq_symm (determinant_one (blockSchur At t one)))
      have hSchurLe := loewnerLe_blockSchur At Bt t one hAtsym hBtsym hA11pos hLe_t
      have hSBat := loewnerLe_at (v := stdBasisVec one zero) hSchurLe
      have hSAq : Δ ⊢[PRAAx] _ := quadForm_stdBasisVec (blockSchur At t one) one zero zero_lt_one
      have hSBq : Δ ⊢[PRAAx] _ := quadForm_stdBasisVec (blockSchur Bt t one) one zero zero_lt_one
      have hSdetLe : Δ ⊢[PRAAx] rationalLE (determinant (blockSchur At t one) one)
          (determinant (blockSchur Bt t one) one) :=
        rationalLE_of_rationalEq (rationalEq_trans hSAq (rationalEq_symm (determinant_one _)))
          (rationalEq_trans hSBq (rationalEq_symm (determinant_one _))) hSBat
      have hProdLe := rationalLE_mul_nonneg (positive_nonneg hA11detPos) (positive_nonneg hSApos) h11le hSdetLe
      have hDetLe : Δ ⊢[PRAAx] rationalLE (determinant At (t + one)) (determinant Bt (t + one)) :=
        rationalLE_of_rationalEq (rationalEq_symm (determinant_blockSchur At t one hA11nz))
          (rationalEq_symm (determinant_blockSchur Bt t one hB11nz)) hProdLe
      have hAeq : Δ ⊢[PRAAx] At ≐ subMat A₁ zero zero (succ t) (succ t) := by
        ipra_congr (subMat (var 0) zero zero (var 1) (var 1) : PTm 2) with [.eqRefl A₁, ht1_eq]
          using [subst_subMat, subst_zero']
      have hBeq : Δ ⊢[PRAAx] Bt ≐ subMat B₁ zero zero (succ t) (succ t) := by
        ipra_congr (subMat (var 0) zero zero (var 1) (var 1) : PTm 2) with [.eqRefl B₁, ht1_eq]
          using [subst_subMat, subst_zero']
      exact rationalLE_congr (determinant_congr hAeq ht1_eq) (determinant_congr hBeq ht1_eq) hDetLe
  have hm := hAll.allE m
  simp only [invFm, A₁, B₁, m₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_determinant,
    subst_subMat, subst_zero', Syn.subst_var, Syn.inst_zero, subst_inst_shift] at hm
  exact rationalLE_of_rationalEq (determinant_congr_matEq _ _ m (subMat_full A m m))
    (determinant_congr_matEq _ _ m (subMat_full B m m)) (hm.impE (le_refl m))

/-- Positive semidefiniteness is preserved on passing to a larger form. -/
theorem posSemiDef_of_loewnerLe {A B m : PTm n}
    (hA : Γ ⊢[PRAAx] posSemiDef A m) (hLe : Γ ⊢[PRAAx] loewnerLe A B m) :
    Γ ⊢[PRAAx] posSemiDef B m := by
  unfold posSemiDef
  ipra_enter with [hA, hLe] using [subst_posSemiDef, subst_loewnerLe]
  exact transitive (posSemiDef_at hA) (loewnerLe_at hLe)

theorem loewnerLe_add_of_posSemiDef (A : PTm n) {B m : PTm n}
    (hB : Γ ⊢[PRAAx] posSemiDef B m) :
    Γ ⊢[PRAAx] loewnerLe A (matAdd A B m m) m := by
  unfold loewnerLe
  ipra_enter with [hB] using [subst_matAdd, subst_posSemiDef]
  exact rationalLE_of_rationalEq
    (rationalEq_trans (rationalEq_of_eq (add_zero_right _)) (rationalEq_recode _))
    (rationalEq_symm (quadForm_matAdd_metric _ _ _ _))
    (rationalLE_add_nonneg (reflexive _) (posSemiDef_at hB))

theorem posSemiDef_matAdd {A B m : PTm n}
    (hA : Γ ⊢[PRAAx] posSemiDef A m) (hB : Γ ⊢[PRAAx] posSemiDef B m) :
    Γ ⊢[PRAAx] posSemiDef (matAdd A B m m) m :=
  posSemiDef_of_loewnerLe hA (loewnerLe_add_of_posSemiDef A hB)

theorem determinant_le_of_add_psd (A B m : PTm n)
    (hAsym : Γ ⊢[PRAAx] symmetric A m) (hBsym : Γ ⊢[PRAAx] symmetric B m)
    (hApos : Γ ⊢[PRAAx] positivePivots A m) (hBpsd : Γ ⊢[PRAAx] posSemiDef B m) :
    Γ ⊢[PRAAx] rationalLE (determinant A m) (determinant (matAdd A B m m) m) :=
  loewnerLe_determinant_le A (matAdd A B m m) m hAsym (symmetric_matAdd A B m hAsym hBsym)
    hApos (loewnerLe_add_of_posSemiDef A hBpsd)

theorem determinant_le_of_gram_add_auto (D G C S b m : PTm n)
    (hDsym : Γ ⊢[PRAAx] symmetric D m) (hDpos : Γ ⊢[PRAAx] positivePivots D m)
    (hGsym : Γ ⊢[PRAAx] symmetric G b) (hGpos : Γ ⊢[PRAAx] positivePivots G b)
    (hSsym : Γ ⊢[PRAAx] symmetric S m)
    (hEq : Γ ⊢[PRAAx] matEq (matAdd D (metricGram G C b m) m m) S m m) :
    Γ ⊢[PRAAx] rationalLE (determinant D m) (determinant S m) := by
  let _ := hSsym
  have hMGpsd := posSemiDef_metricGram G C b m (posSemiDef_of_positivePivots G b hGsym hGpos)
  have hMGsym := metricGram_symmetric G C b m hGsym
  have hLeSum := determinant_le_of_add_psd D (metricGram G C b m) m hDsym hMGsym hDpos hMGpsd
  exact rationalLE_of_rationalEq_right (determinant_congr_matEq _ _ m hEq) hLeSum

/-- For nonsingular symmetric matrices the inverse difference is a sum of two pullbacks.
Positivity enters only in the order comparison below. -/
theorem ratInv_sub_gram (A B m : PTm n)
    (hAsym : Γ ⊢[PRAAx] symmetric A m) (hBsym : Γ ⊢[PRAAx] symmetric B m)
    (ha : Γ ⊢[PRAAx] nonzero (determinant A m)) (hb : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    let X := ratInv A m
    let Y := ratInv B m
    let D := matSub X Y m m
    Γ ⊢[PRAAx] matEq (matAdd (metricGram A D m m) (metricGram (matSub B A m m) Y m m) m m) D m m := by
  intro X Y D
  let T := matMul (matMul D A m m m) Y m m m
  have hX := ratInv_symmetric A m hAsym ha
  have hY := ratInv_symmetric B m hBsym hb
  have hD := symmetric_to_matEq_transpose (symmetric_matSub X Y m hX hY)
  -- Dᵀ A D = D − D A Y since A X = I.
  have hFirst : Γ ⊢[PRAAx] matEq (metricGram A D m m) (matSub D T m m) m m :=
    ipra_chain matEq_trans [
      matMul_congr_left D m m m (matMul_congr_left A m m m hD),
      matMul_sub_right (matMul D A m m m) X Y m m m,
      matSub_congr_matEq (matMul_inverse_pair_right D m (ratInv_mul_right A m ha)) (matEq_refl T m m)]
  -- Yᵀ (B − A) = D A since Y B = X A.
  have hSecond : Γ ⊢[PRAAx] matEq (matMul (transpose Y m m) (matSub B A m m) m m m)
      (matMul D A m m m) m m := by
    dsimp only [D]
    ipra_mat_expr [symmetric_to_matEq_transpose hY, ratInv_mul_left B m hb, ratInv_mul_left A m ha]
  exact matEq_trans (matAdd_congr_matEq hFirst (matMul_congr_left Y m m m hSecond))
    (matAdd_sub_cancel D T m m)

/-- Inversion reverses the Loewner order on positive definite matrices. -/
theorem loewnerLe_ratInv (A B m : PTm n)
    (hAsym : Γ ⊢[PRAAx] symmetric A m) (hBsym : Γ ⊢[PRAAx] symmetric B m)
    (hApos : Γ ⊢[PRAAx] positivePivots A m) (hLe : Γ ⊢[PRAAx] loewnerLe A B m) :
    Γ ⊢[PRAAx] loewnerLe (ratInv B m) (ratInv A m) m := by
  have hBpos := positivePivots_of_loewnerLe A B m hAsym hBsym hApos hLe
  have ha := symmetric_positive_nonzero A m hAsym hApos
  have hb := symmetric_positive_nonzero B m hBsym hBpos
  have diff := (loewnerLe_iff_posSemiDef_matSub A B m).iffMp hLe
  refine (loewnerLe_iff_posSemiDef_matSub (ratInv B m) (ratInv A m) m).iffMpr ?_
  refine posSemiDef_congr_matEq (ratInv_sub_gram A B m hAsym hBsym ha hb) ?_
  exact posSemiDef_matAdd
    (posSemiDef_metricGram A _ m m (posSemiDef_of_positivePivots A m hAsym hApos))
    (posSemiDef_metricGram _ _ m m diff)

/-! ## Section 3: Fischer's Inequality and Uniform / Trace-Form Block Hadamard Bounds -/

theorem fischer_inequality (M p q : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q))
    (hPos : Γ ⊢[PRAAx] positivePivots M (p + q)) :
    Γ ⊢[PRAAx] rationalLE (determinant M (p + q))
      (multiply (determinant (subMat M zero zero p p) p) (determinant (subMat M p p q q) q)) := by
  let M₁₁ := subMat M zero zero p p
  let M₁₂ := subMat M zero p p q
  let M₂₁ := subMat M p zero q p
  let M₂₂ := subMat M p p q q
  have hBdr := positivePivots_bordered_mpr M p q hSym hPos
  have hM11pos : Γ ⊢[PRAAx] positivePivots M₁₁ p := hBdr.andE₁
  have hSpos : Γ ⊢[PRAAx] positivePivots (blockSchur M p q) q := hBdr.andE₂
  have hM11sym : Γ ⊢[PRAAx] symmetric M₁₁ p :=
    symmetric_principal_subMat (le_congr (zero_add p).eqSymm (.eqRefl _) (le_add_right p q)) hSym
  have hM22sym : Γ ⊢[PRAAx] symmetric M₂₂ q := symmetric_principal_subMat (le_refl (p + q)) hSym
  have hM11detPos : Γ ⊢[PRAAx] positive (determinant M₁₁ p) :=
    positive_determinant_of_positivePivots M₁₁ p hM11sym hM11pos
  have hM11nz : Γ ⊢[PRAAx] nonzero (determinant M₁₁ p) := positive_nonzero hM11detPos
  have hSsym : Γ ⊢[PRAAx] symmetric (blockSchur M p q) q := symmetric_blockSchur M p q hSym hM11nz
  let T := matMul (matMul M₂₁ (ratInv M₁₁ p) q p p) M₁₂ q p q
  have hDetSLe := determinant_le_of_gram_add_auto (blockSchur M p q) (ratInv M₁₁ p) M₁₂ M₂₂ p q
    hSsym hSpos (ratInv_symmetric M₁₁ p hM11sym hM11nz) (positivePivots_ratInv M₁₁ p hM11sym hM11pos)
    hM22sym (matEq_trans (matAdd_congr_matEq (matEq_refl (blockSchur M p q) q q)
      (metricGram_schur_term M p q hSym)) (matAdd_sub_cancel M₂₂ T q q))
  have hScaled := rationalLE_mul_pos_left hM11detPos hDetSLe
  exact rationalLE_of_rationalEq_left (rationalEq_symm (determinant_blockSchur M p q hM11nz)) hScaled

/-- Product integrand `det (blk M k k h)` encoded as a `PTm 2` body for `ratProd` over `pairT M h`. -/
def blockDetBody : PTm 2 :=
  determinant (blk (fstT (var 1)) (var 0) (var 0) (sndT (var 1))) (sndT (var 1))

/-- Product `∏_{r < v} det (blk M r r h)` of determinants of the diagonal `h × h` blocks of `M`. -/
def diagBlockDetProd (M v h : PTm n) : PTm n :=
  ratProd blockDetBody v (pairT M h)

@[simp] theorem subst_diagBlockDetProd {l : ℕ} (σ : Fin n → PTm l) (M v h : PTm n) :
    Syn.subst σ (diagBlockDetProd M v h) =
      diagBlockDetProd (Syn.subst σ M) (Syn.subst σ v) (Syn.subst σ h) := by
  simp only [diagBlockDetProd, subst_ratProd, subst_pairT]

theorem inst2_blockDetBody (k M h : PTm n) :
    Γ ⊢[PRAAx] inst2 blockDetBody k (pairT M h) ≐ determinant (blk M k k h) h := by
  simp only [blockDetBody, inst2, subst_determinant, subst_blk, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have eF : Γ ⊢[PRAAx] fstT (pairT M h) ≐ M := fst_pair M h
  have eS : Γ ⊢[PRAAx] sndT (pairT M h) ≐ h := snd_pair M h
  ipra_congr (determinant (blk (var 0) (var 1) (var 1) (var 2)) (var 2) : PTm 3)
    with [eF, .eqRefl k, eS] using [subst_determinant, subst_blk]

theorem diagBlockDetProd_zero (M h : PTm n) :
    Γ ⊢[PRAAx] diagBlockDetProd M zero h ≐ scalarOne :=
  ratProd_zero blockDetBody (pairT M h)

theorem diagBlockDetProd_succ (M k h : PTm n) :
    Γ ⊢[PRAAx] diagBlockDetProd M (succ k) h ≐
      multiply (diagBlockDetProd M k h) (determinant (blk M k k h) h) :=
  (ratProd_succ blockDetBody k (pairT M h)).eqTrans
    (multiply_congr (.eqRefl (diagBlockDetProd M k h)) (inst2_blockDetBody k M h))

theorem block_hadamard_inequality (M v h : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (v * h))
    (hPos : Γ ⊢[PRAAx] positivePivots M (v * h)) :
    Γ ⊢[PRAAx] rationalLE (determinant M (v * h)) (diagBlockDetProd M v h) := by
  let M₁ := Syn.shift M; let v₁ := Syn.shift v; let h₁ := Syn.shift h
  let invFm : Fm PTm (n + 1) :=
    le (var 0) v₁ ⟶
      rationalLE
        (determinant (subMat M₁ zero zero ((var 0) * h₁) ((var 0) * h₁)) ((var 0) * h₁))
        (diagBlockDetProd M₁ (var 0) h₁)
  have hAll : Γ ⊢[PRAAx] .all invFm := by
    ipra_binduct_all
    · dsimp only [invFm, M₁, v₁, h₁]
      simp only [Fm.subst_imp, subst_le, subst_rationalLE, subst_determinant,
        subst_subMat, subst_diagBlockDetProd, PTm.subst_mul, subst_zero', Syn.subst_var,
        Syn.inst_zero, subst_inst_shift]
      refine .impI ?_
      have hz0 : (le zero v :: Γ) ⊢[PRAAx] zero * h ≐ zero := zero_mul h
      have hzD : (le zero v :: Γ) ⊢[PRAAx]
          rationalEq (determinant (subMat M zero zero (zero * h) (zero * h)) (zero * h)) scalarOne :=
        rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl _) hz0)) (determinant_zero _)
      exact rationalLE_of_rationalEq (rationalEq_symm hzD)
        (rationalEq_symm (rationalEq_of_eq (diagBlockDetProd_zero M h))) (reflexive scalarOne)
    · dsimp only [invFm, M₁, v₁, h₁]
      simp only [Fm.subst_imp, subst_le, subst_rationalLE, subst_determinant,
        subst_subMat, subst_diagBlockDetProd, PTm.subst_mul, subst_zero',
        subst_repl_shift, PTm.subst_succ, Syn.subst_var]
      refine .impI ?_
      let k : PTm (n + 1) := var 0
      let Δ := le (succ k) v₁ :: invFm :: Γ.map Fm.shift
      have hSym₀ : (Γ.map Fm.shift) ⊢[PRAAx] symmetric M₁ (v₁ * h₁) := by
        simpa only [M₁, v₁, h₁, Fm.shift, Syn.shift, subst_symmetric, PTm.subst_mul] using hSym.shift
      have hPos₀ : (Γ.map Fm.shift) ⊢[PRAAx] positivePivots M₁ (v₁ * h₁) := by
        simpa only [M₁, v₁, h₁, Fm.shift, Syn.shift, subst_positivePivots, PTm.subst_mul] using hPos.shift
      have hk_lt : Δ ⊢[PRAAx] lt k v₁ := Prf.hyp0
      have hk_le : Δ ⊢[PRAAx] le k v₁ := le_of_lt hk_lt
      have hkh1 : Δ ⊢[PRAAx] succ k * h₁ ≐ k * h₁ + h₁ :=
        (congrMul (succ_eq_add_one k) (.eqRefl h₁)).eqTrans
          ((add_mul k one h₁).eqTrans (congrAdd (.eqRefl (k * h₁)) (one_mul h₁)))
      have hsk_le_vh : Δ ⊢[PRAAx] le (zero + (k * h₁ + h₁)) (v₁ * h₁) :=
        le_congr (hkh1.eqTrans (zero_add (k * h₁ + h₁)).eqSymm) (.eqRefl (v₁ * h₁))
          (mul_le_mul_right h₁ hk_lt)
      let Mk := subMat M₁ zero zero (k * h₁ + h₁) (k * h₁ + h₁)
      have hMksym : Δ ⊢[PRAAx] symmetric Mk (k * h₁ + h₁) := symmetric_principal_subMat hsk_le_vh hSym₀.wk.wk
      have hMkpos : Δ ⊢[PRAAx] positivePivots Mk (k * h₁ + h₁) :=
        positivePivots_principal_subMat M₁ zero (k * h₁ + h₁) (v₁ * h₁) hsk_le_vh hSym₀.wk.wk hPos₀.wk.wk
      have hFisch := fischer_inequality Mk (k * h₁) h₁ hMksym hMkpos
      have hSub11 : Δ ⊢[PRAAx] matEq (subMat Mk zero zero (k * h₁) (k * h₁))
          (subMat M₁ zero zero (k * h₁) (k * h₁)) (k * h₁) (k * h₁) :=
        matEq_subMat_zero_nested M₁ (k * h₁ + h₁) (k * h₁) (le_add_right (k * h₁) h₁)
      have hSub22 : Δ ⊢[PRAAx] matEq (subMat Mk (k * h₁) (k * h₁) h₁ h₁) (blk M₁ k k h₁) h₁ h₁ :=
        matEq_subMat (le_refl (k * h₁ + h₁)) (le_refl (k * h₁ + h₁))
          (subMat_full M₁ (k * h₁ + h₁) (k * h₁ + h₁))
      have hB22sym : Δ ⊢[PRAAx] symmetric (subMat Mk (k * h₁) (k * h₁) h₁ h₁) h₁ :=
        symmetric_principal_subMat (le_refl (k * h₁ + h₁)) hMksym
      have hB22pos : Δ ⊢[PRAAx] positivePivots (subMat Mk (k * h₁) (k * h₁) h₁ h₁) h₁ :=
        positivePivots_principal_subMat Mk (k * h₁) h₁ (k * h₁ + h₁) (le_refl (k * h₁ + h₁)) hMksym hMkpos
      have hBlkPos := positive_of_rationalEq (positive_determinant_of_positivePivots _ h₁ hB22sym hB22pos)
        (determinant_congr_matEq _ _ h₁ hSub22)
      have hIH : Δ ⊢[PRAAx] rationalLE (determinant (subMat M₁ zero zero (k * h₁) (k * h₁)) (k * h₁))
          (diagBlockDetProd M₁ k h₁) := (Prf.hyp1 : Δ ⊢[PRAAx] invFm).impE hk_le
      have hFisch' : Δ ⊢[PRAAx] rationalLE (determinant Mk (k * h₁ + h₁))
          (multiply (determinant (subMat M₁ zero zero (k * h₁) (k * h₁)) (k * h₁))
            (determinant (blk M₁ k k h₁) h₁)) :=
        rationalLE_of_rationalEq_right
          (rationalEq_multiply_congr (determinant_congr_matEq _ _ (k * h₁) hSub11)
            (determinant_congr_matEq _ _ h₁ hSub22))
          hFisch
      have hStepMul := multiply_monotone_right _ _ (determinant (blk M₁ k k h₁) h₁)
        (le_of_lt hBlkPos) hIH
      have hProdLe := transitive hFisch' hStepMul
      have hMkeq : Δ ⊢[PRAAx] Mk ≐ subMat M₁ zero zero (succ k * h₁) (succ k * h₁) := by
        ipra_congr (subMat (var 0) zero zero (var 1) (var 1) : PTm 2) with [.eqRefl M₁, hkh1.eqSymm]
          using [subst_subMat, subst_zero']
      exact rationalLE_of_rationalEq
        (rationalEq_of_eq (determinant_congr hMkeq hkh1.eqSymm))
        (rationalEq_of_eq (diagBlockDetProd_succ M₁ k h₁).eqSymm)
        hProdLe
  have hv := hAll.allE v
  simp only [invFm, M₁, v₁, h₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_determinant,
    subst_subMat, subst_diagBlockDetProd, PTm.subst_mul, subst_zero', Syn.subst_var, Syn.inst_zero,
    subst_inst_shift] at hv
  exact rationalLE_of_rationalEq_left (determinant_congr_matEq _ _ (v * h) (subMat_full M (v * h) (v * h)))
    (hv.impE (le_refl v))

private theorem traceForm_diagBlockDetProd (T G v h : PTm n) :
    Γ ⊢[PRAAx] rationalEq (diagBlockDetProd (traceForm T G v h) v h)
      (multiply (power (determinant T h) v) (diagBlockDetProd G v h)) := by
  let T₁ := Syn.shift T; let G₁ := Syn.shift G; let v₁ := Syn.shift v; let h₁ := Syn.shift h
  let lhs := diagBlockDetProd (traceForm T₁ G₁ v₁ h₁) (var 0) h₁
  let rhs := multiply (power (determinant T₁ h₁) (var 0)) (diagBlockDetProd G₁ (var 0) h₁)
  let invFm : Fm PTm (n + 1) := le (var 0) v₁ ⟶ rationalEq lhs rhs
  have hAll : Γ ⊢[PRAAx] .all invFm := by
    ipra_binduct_all
    · dsimp only [invFm, lhs, rhs, T₁, G₁, v₁, h₁]
      simp only [Fm.subst_imp, subst_le, subst_rationalEq,
        subst_multiply, subst_power, subst_determinant, subst_diagBlockDetProd, subst_traceForm,
        Syn.subst_var, Syn.inst_zero, subst_inst_shift]
      refine .impI ?_
      have hL : (le zero v :: Γ) ⊢[PRAAx] rationalEq (diagBlockDetProd (traceForm T G v h) zero h) scalarOne :=
        rationalEq_of_eq (diagBlockDetProd_zero (traceForm T G v h) h)
      have hR : (le zero v :: Γ) ⊢[PRAAx] rationalEq
          (multiply (power (determinant T h) zero) (diagBlockDetProd G zero h)) scalarOne :=
        rationalEq_trans (rationalEq_of_eq (multiply_congr (power_zero _) (diagBlockDetProd_zero G h)))
          (rationalEq_trans (rationalEq_of_eq (multiply_one_right scalarOne)) (rationalEq_recode scalarOne))
      exact rationalEq_trans hL (rationalEq_symm hR)
    · dsimp only [invFm, lhs, rhs, T₁, G₁, v₁, h₁]
      simp only [Fm.subst_imp, subst_le, subst_rationalEq,
        subst_multiply, subst_power, subst_determinant, subst_diagBlockDetProd, subst_traceForm,
        subst_repl_shift, PTm.subst_succ, Syn.subst_var]
      refine .impI ?_
      let k : PTm (n + 1) := var 0
      let Δ := le (succ k) v₁ :: invFm :: Γ.map Fm.shift
      have hk_lt : Δ ⊢[PRAAx] lt k v₁ := Prf.hyp0
      have hk_le : Δ ⊢[PRAAx] le k v₁ := le_of_lt hk_lt
      have hIH : Δ ⊢[PRAAx] rationalEq (diagBlockDetProd (traceForm T₁ G₁ v₁ h₁) k h₁)
          (multiply (power (determinant T₁ h₁) k) (diagBlockDetProd G₁ k h₁)) :=
        (Prf.hyp1 : Δ ⊢[PRAAx] invFm).impE hk_le
      have hBlk : Δ ⊢[PRAAx] rationalEq (determinant (blk (traceForm T₁ G₁ v₁ h₁) k k h₁) h₁)
          (multiply (determinant T₁ h₁) (determinant (blk G₁ k k h₁) h₁)) :=
        rationalEq_trans (determinant_congr_matEq _ _ h₁ (blk_traceForm T₁ G₁ v₁ h₁ k k hk_lt hk_lt))
          (determinant_matMul T₁ (blk G₁ k k h₁) h₁)
      have hL := rationalEq_trans (rationalEq_of_eq (diagBlockDetProd_succ (traceForm T₁ G₁ v₁ h₁) k h₁))
        (rationalEq_multiply_congr hIH hBlk)
      let pT := power (determinant T₁ h₁) k
      let dT := determinant T₁ h₁
      let pG := diagBlockDetProd G₁ k h₁
      let bG := determinant (blk G₁ k k h₁) h₁
      have hReassoc : Δ ⊢[PRAAx] multiply (multiply pT pG) (multiply dT bG) ≐
          multiply (multiply pT dT) (multiply pG bG) :=
        (multiply_associative pT pG (multiply dT bG)).eqTrans
          ((multiply_congr (.eqRefl pT) ((multiply_associative pG dT bG).eqSymm.eqTrans
            ((multiply_congr (multiply_commutative pG dT) (.eqRefl bG)).eqTrans
              (multiply_associative dT pG bG)))).eqTrans
            (multiply_associative pT dT (multiply pG bG)).eqSymm)
      have hR := rationalEq_of_eq ((multiply_congr (power_succ dT k) (diagBlockDetProd_succ G₁ k h₁)).eqTrans
        hReassoc.eqSymm)
      exact rationalEq_trans hL (rationalEq_symm hR)
  have hv := hAll.allE v
  simp only [invFm, lhs, rhs, T₁, G₁, v₁, h₁, Fm.subst_imp, subst_le, subst_rationalEq,
    subst_multiply, subst_power, subst_determinant, subst_diagBlockDetProd, subst_traceForm,
    Syn.subst_var, Syn.inst_zero, subst_inst_shift] at hv
  exact hv.impE (le_refl v)

theorem traceForm_block_hadamard (T G v h : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric (traceForm T G v h) (v * h))
    (hPos : Γ ⊢[PRAAx] positivePivots (traceForm T G v h) (v * h)) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (power (determinant T h) v) (determinant G (v * h)))
      (multiply (power (determinant T h) v) (diagBlockDetProd G v h)) :=
  rationalLE_of_rationalEq (determinant_traceForm T G v h) (traceForm_diagBlockDetProd T G v h)
    (block_hadamard_inequality (traceForm T G v h) v h hSym hPos)

theorem hermitian_block_hadamard (T G v h : PTm n)
    (hTdet : Γ ⊢[PRAAx] positive (determinant T h))
    (hSym : Γ ⊢[PRAAx] symmetric (traceForm T G v h) (v * h))
    (hPos : Γ ⊢[PRAAx] positivePivots (traceForm T G v h) (v * h)) :
    Γ ⊢[PRAAx] rationalLE (determinant G (v * h)) (diagBlockDetProd G v h) :=
  rationalLE_cancel_pos_left (positive_power (determinant T h) v hTdet)
    (traceForm_block_hadamard T G v h hSym hPos)

theorem hermitian_block_hadamard_of_pivots (T G v h : PTm n)
    (hTsym : Γ ⊢[PRAAx] symmetric T h) (hTpos : Γ ⊢[PRAAx] positivePivots T h)
    (hSym : Γ ⊢[PRAAx] symmetric (traceForm T G v h) (v * h))
    (hPos : Γ ⊢[PRAAx] positivePivots (traceForm T G v h) (v * h)) :
    Γ ⊢[PRAAx] rationalLE (determinant G (v * h)) (diagBlockDetProd G v h) :=
  hermitian_block_hadamard T G v h (positive_determinant_of_positivePivots T h hTsym hTpos) hSym hPos

/-! ## Section 4: Axiom Audit -/

#print axioms determinant_one
#print axioms positive_right_of_mul_pos
#print axioms positive_power
#print axioms rationalLE_mul_pos_left
#print axioms rationalLE_cancel_pos_left
#print axioms leadingPrincipalMinorsPos_at
#print axioms positive_determinant_of_positivePivots
#print axioms leadingPrincipalMinorsPos_of_positivePivots
#print axioms positivePivots_of_leadingPrincipalMinorsPos
#print axioms sylvester_iff
#print axioms sylvester_posDef_iff
#print axioms loewnerLe_refl
#print axioms loewnerLe_trans
#print axioms loewnerLe_congr_matEq
#print axioms loewnerLe_iff_posSemiDef_matSub
#print axioms loewnerLe_scaleMat
#print axioms loewnerLe_add
#print axioms loewnerLe_metricGram
#print axioms loewnerLe_principal_subMat
#print axioms positivePivots_of_loewnerLe
#print axioms symmetric_blockSchur
#print axioms loewnerLe_blockSchur
#print axioms loewnerLe_pivot_le
#print axioms loewnerLe_determinant_le
#print axioms posSemiDef_of_loewnerLe
#print axioms loewnerLe_add_of_posSemiDef
#print axioms posSemiDef_matAdd
#print axioms determinant_le_of_add_psd
#print axioms determinant_le_of_gram_add_auto
#print axioms ratInv_sub_gram
#print axioms loewnerLe_ratInv
#print axioms fischer_inequality
#print axioms inst2_blockDetBody
#print axioms diagBlockDetProd_zero
#print axioms diagBlockDetProd_succ
#print axioms block_hadamard_inequality
#print axioms traceForm_block_hadamard
#print axioms hermitian_block_hadamard
#print axioms hermitian_block_hadamard_of_pivots

end LeanProofs.IPRA.Analysis.RationalLoewnerAndFischer

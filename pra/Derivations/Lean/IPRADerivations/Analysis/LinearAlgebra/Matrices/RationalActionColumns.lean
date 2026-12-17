import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitSecondMoment
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutedBlocks

/-! # Horizontal concatenation of a finite action

Multiplication on the left of the entire list of action matrices is
the same as permuting its block columns. The permutation matrix is
integral even when the action matrices have denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalPermutationSum (range_at)
open RationalArgmin (subst_rationalEq)
open RationalBlockMatrices (subMat subst_subMat subMat_at)
open RationalBlockProjection (permute subst_permute permute_selector)
open RationalBlockRank (selector subst_selector column matEq_of_selectors onSelectors)
open RationalDivision (rationalEq_of_eq)
open RationalKroneckerProduct (kron_lt_mul lt_factor_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {U p q : PTm 2} {m N x w i j : PTm n}

private def horizontalBody (U : PTm 2) : PTm 3 :=
  let k := fstT (var 2)
  cell (inst2 U (quo (var 1) k) (sndT (var 2))) (var 0) (rem (var 1) k)

/-- Place the first N matrices of U, each of size m by k, side by side. -/
def horizontal (U : PTm 2) (m k N x : PTm n) :=
  table (horizontalBody U) m (N*k) (pairT k x)

ipra_subst horizontal [subst_table]

theorem horizontal_at (U : PTm 2) (x : PTm n) {k a b : PTm n}
    (hj : Γ ⊢[PRAAx] lt j N) (ha : Γ ⊢[PRAAx] lt a m) (hb : Γ ⊢[PRAAx] lt b k) :
    Γ ⊢[PRAAx] cell (horizontal U m k N x) a (j*k+b) ≐ cell (inst2 U j x) a b := by
  have h := kron_lt_mul hj hb
  have qr := div_mod_unique_at (lt_factor_right h) (.eqRefl (k*j+b)) hb
  refine (cell_congr (.eqRefl _) (.eqRefl _) (congrAdd (mul_comm j k) (.eqRefl _))).eqTrans ?_
  refine (table_lookup (horizontalBody U) m (N*k) (pairT k x) a _ ha h).eqTrans ?_
  simp only [horizontalBody,subst_cell,subst_inst2,rem,quo,subst_ap2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw [fst_pair,snd_pair,qr.andE₁,qr.andE₂] using [subst_cell,subst_inst2]

theorem horizontal_selector (U : PTm 2) (m k x : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (matMul (horizontal U m k N x) (selector N k j) m (N*k) k)
      (inst2 U j x) m k := by
  refine matEq_trans (column _ _ _ hj) ?_
  unfold matEq matEqRow
  ipra_enter [ha,hb] with [hj] using [subst_subMat,subst_horizontal,subst_inst2,subst_cell,subst_rationalEq]
  exact rationalEq_of_eq ((subMat_at _ _ _ _ _ _ _ ha hb).eqTrans
    ((cell_congr (.eqRefl _) (zero_add _) (.eqRefl _)).eqTrans (horizontal_at U _ hj ha hb)))

private theorem multiply_column (h : Γ ⊢[PRAAx] leftAt U p q N m x w i)
    (hj : Γ ⊢[PRAAx] lt j N) :
    let A := horizontal U m m N x
    let Q := permute (sequence p N (pairT i w)) m N
    let B := selector N m j
    Γ ⊢[PRAAx] matEq (matMul (matMul (inst2 U i x) A m m (N*m)) B m (N*m) m)
      (matMul (matMul A Q m (N*m) (N*m)) B m (N*m) m) m m := by
  intro A Q B
  have r := h.andE₁.andE₁
  have hi := range_at p _ _ _ r hj
  have eq : Γ ⊢[PRAAx] matEq (inst2 U (inst2 p j (pairT i w)) x)
      (matMul (inst2 U i x) (inst2 U j x) m m m) m m := by
    ipra_elim h.andE₂ at j with [hj] using [subst_matEq,subst_matMul,subst_inst2]
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_
  refine matEq_trans (matMul_congr_right _ _ _ _ (horizontal_selector U m m x hj)) ?_
  refine matEq_trans (matEq_symm eq) (matEq_symm ?_)
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right _ _ _ _ (permute_selector m r hj)) (horizontal_selector U m m x hi))

theorem horizontal_action (h : Γ ⊢[PRAAx] leftAt U p q N m x w i) :
    let A := horizontal U m m N x
    let Q := permute (sequence p N (pairT i w)) m N
    Γ ⊢[PRAAx] matEq (matMul (inst2 U i x) A m m (N*m)) (matMul A Q m (N*m) (N*m)) m (N*m) := by
  dsimp only
  refine matEq_congr (.eqRefl _) (.eqRefl _) (one_mul m) (.eqRefl _) ?_
  apply matEq_of_selectors
  unfold onSelectors
  ipra_enter [hj] with [h] using [subst_leftAt,subst_horizontal,subst_inst2,subst_matEq,subst_matMul,
    subst_selector,subst_permute,subst_sequence]
  ipra_rw [one_mul] using [subst_matEq,subst_matMul]
  exact multiply_column h hj

#print axioms horizontal_selector
#print axioms horizontal_action

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy

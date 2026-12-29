import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic

/-! # Columns of square matrices in row-major order

Column k is the vectorization of F(k,x). A fixed operator on the rows
that fixes these columns also fixes every prefix. The trace covector
uses the opposite order of the two indices. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalOperatorColumns

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open RationalArgmin (subst_rationalEq)
open RationalBlockMatrices (subMat subst_subMat)
open RationalDivision (rationalEq_of_eq)
open RationalIndependentColumns (selectedProjector selected_projector)
open RationalKroneckerProduct (kron_lt_mul lt_factor_right)
open RationalLocalLattice (subMat_zero_at)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (matMul_fixed_cols)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m N K i j k r : PTm n}

private def body (F : PTm 2) : PTm 3 :=
  let m := fstT (var 2)
  cell (inst2 F (var 1) (sndT (var 2))) (quo (var 0) m) (rem (var 0) m)

def pack (F : PTm 2) (m N x : PTm n) :=
  table (body F) (m*m) N (pairT m x)

private def rowBody : PTm 3 :=
  let m := fstT (var 2)
  cell (sndT (var 2)) (rem (var 1) m) (quo (var 1) m)

def traceRow (X m : PTm n) :=
  table rowBody one (m*m) (pairT m X)

ipra_subst pack [subst_table,subst_pairT]
ipra_subst traceRow [subst_table,subst_pairT]

theorem pack_read (F : PTm 2) (x : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (m*m)) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] cell (pack F m N x) r k ≐ cell (inst2 F k x) (quo r m) (rem r m) := by
  ipra_table hr hk [body,subst_cell,subst_inst2,quo,rem]

theorem traceRow_read (X : PTm n) (hr : Γ ⊢[PRAAx] lt r (m*m)) :
    Γ ⊢[PRAAx] cell (traceRow X m) zero r ≐ cell X (rem r m) (quo r m) := by
  ipra_table (le_refl one) hr [rowBody,subst_cell,quo,rem]

private theorem address (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] lt (i*m+j) (m*m) ⋏ (quo (i*m+j) m ≐ i) ⋏ (rem (i*m+j) m ≐ j) := by
  have e := congrAdd (Γ := Γ) (mul_comm i m) (.eqRefl j)
  have hr := lt_congr e.eqSymm (.eqRefl _) (kron_lt_mul hi hj)
  exact .andI hr (div_mod_unique_at (lt_factor_right hr) e hj)

theorem pack_at (F : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] cell (pack F m N x) (i*m+j) k ≐ cell (inst2 F k x) i j := by
  have a := address hi hj
  exact (pack_read F x a.andE₁ hk).eqTrans (cell_congr (.eqRefl _) a.andE₂.andE₁ a.andE₂.andE₂)

theorem traceRow_at (X : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (traceRow X m) zero (i*m+j) ≐ cell X j i := by
  have a := address hi hj
  exact (traceRow_read X a.andE₁).eqTrans (cell_congr (.eqRefl _) a.andE₂.andE₂ a.andE₂.andE₁)

theorem pack_prefix (F : PTm 2) (m x : PTm n) (h : Γ ⊢[PRAAx] le N K) :
    Γ ⊢[PRAAx] matEq (subMat (pack F m K x) zero zero (m*m) N) (pack F m N x) (m*m) N := by
  unfold matEq matEqRow
  ipra_enter [hr,hk] with [h] using [subst_subMat,subst_pack,subst_rationalEq,subst_cell]
  exact rationalEq_of_eq ((subMat_zero_at _ _ _ _ _ hr hk).eqTrans
    ((pack_read F _ hr (lt_of_lt_of_le hk h)).eqTrans (pack_read F _ hr hk).eqSymm))

theorem fixes_prefix_of_fixed {P x : PTm n} {F : PTm 2} (h : Γ ⊢[PRAAx] le N K)
    (fix : Γ ⊢[PRAAx] matEq (matMul P (pack F m K x) (m*m) (m*m) K) (pack F m K x) (m*m) K) :
    Γ ⊢[PRAAx] matEq (matMul P (pack F m N x) (m*m) (m*m) N) (pack F m N x) (m*m) N :=
  matMul_fixed_cols fix (le_congr (zero_add N).eqSymm (.eqRefl _) h) (pack_prefix F m x h)

theorem fixes_prefix (F : PTm 2) (m x : PTm n) (h : Γ ⊢[PRAAx] le N K) :
    let P := selectedProjector (identityMat (m*m)) (pack F m K x) (m*m) K
    Γ ⊢[PRAAx] matEq (matMul P (pack F m N x) (m*m) (m*m) N) (pack F m N x) (m*m) N :=
  fixes_prefix_of_fixed h (selected_projector _ _ _ _
    (RationalIdentityMetric.sym (m*m)) (RationalIdentityMetric.pivots (m*m))).andE₂.andE₂

#print axioms pack_at
#print axioms traceRow_at
#print axioms pack_prefix
#print axioms fixes_prefix_of_fixed
#print axioms fixes_prefix

end LeanProofs.IPRA.Analysis.RationalOperatorColumns

import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowTransport

/-! # A stack of consecutive rational matrix powers

The block at index r is U^r, starting with the identity. Thus the
stack has full column rank and right multiplication acts blockwise.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockMatrices (subMat subMat_at subst_subMat)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFullRankSolver (fullColumns full_of_left_inverse)
open RationalKroneckerProduct (kron_lt_mul kron_quo_lt lt_factor_right)
open RationalLocalDefect (matEq_subMat matMul_subMat_rows)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {U Y N m r i j : PTm n}

private def powerRow : PTm 2 :=
  let d := sndT (var 1)
  entry (power (fstT (var 1)) d (quo (var 0) d)) (rem (var 0) d)

def powerRows (U m N : PTm n) := sequence powerRow (N*m) (pairT U m)
ipra_subst powerRows [subst_sequence]

theorem row_at (U : PTm n) (hr : Γ ⊢[PRAAx] lt r N) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (powerRows U m N) (m*r+i) ≐ entry (power U m r) i := by
  have h := kron_lt_mul hr hi
  have qr := div_mod_unique_at (lt_factor_right h) (.eqRefl (m*r+i)) hi
  refine (sequence_decode powerRow (x := pairT U m) h).eqTrans ?_
  have step : Γ ⊢[PRAAx] inst2 powerRow (m*r+i) (pairT U m) ≐
      entry (power U m (quo (m*r+i) m)) (rem (m*r+i) m) := by
    ipra_eval [powerRow,subst_entry,subst_power]
  refine step.eqTrans ?_
  ipra_rw [qr.andE₁,qr.andE₂] using [subst_entry,subst_power]

theorem powerRows_block (U m : PTm n) (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] matEq (subMat (powerRows U m N) (m*r) zero m m) (power U m r) m m := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hr] using [subst_subMat,subst_powerRows,subst_power,subst_rationalEq,subst_cell]
  ipra_scope [i,j] sh Δ shifting [U,m,N,r]
  exact rationalEq_of_eq ((subMat_at _ _ _ _ _ _ _ hi hj).eqTrans
    (entry_congr (row_at U' hr hi) (zero_add j)))

theorem block_bound (m : PTm n) (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] le (m*r+m) (N*m) :=
  le_congr ((mul_comm _ _).eqTrans (mul_succ _ _)) (.eqRefl _) (mul_le_mul_right m hr)

theorem powerRows_full (U m : PTm n) (h : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] fullColumns (powerRows U m N) (N*m) m := by
  have h0 : Γ ⊢[PRAAx] lt zero N := h
  have range := block_bound m h0
  have dim := le_congr (Γ := Γ) (zero_add m).eqSymm (.eqRefl m) (le_refl m)
  let L := N*m
  let S := powerRows U m N
  have take := matMul_subMat_rows (identityMat L) S (m*zero) m L L m range
  exact full_of_left_inverse (matEq_trans take
    (matEq_trans (matEq_subMat range dim (matMul_id_left S L m))
      (matEq_trans (powerRows_block U m h0) (matEq_of_eq (power_zero U m)))))

theorem product_block (U Y m : PTm n) (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] matEq (subMat (matMul (powerRows U m N) Y (N*m) m m) (m*r) zero m m)
      (matMul (power U m r) Y m m m) m m :=
  matEq_trans (matEq_symm (matMul_subMat_rows _ _ _ _ _ _ _ (block_bound m hr)))
    (matMul_congr_left Y m m m (powerRows_block U m hr))

theorem product_at (U Y : PTm n) (hi : Γ ⊢[PRAAx] lt i (N*m)) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (powerRows U m N) Y (N*m) m m) i j)
      (cell (matMul (power U m (quo i m)) Y m m m) (rem i m) j) := by
  have d := div_mod_at (x := i) (lt_factor_right hi)
  have block := product_block U Y m (kron_quo_lt hi)
  refine rationalEq_trans (rationalEq_of_eq ?_) (matEq_at block d.andE₂ hj)
  exact (cell_congr (.eqRefl _) d.andE₁ (zero_add j).eqSymm).eqTrans
    (subMat_at _ _ _ _ _ _ _ d.andE₂ hj).eqSymm

#print axioms powerRows_full
#print axioms product_at

end LeanProofs.IPRA.Analysis.RationalCyclicAction

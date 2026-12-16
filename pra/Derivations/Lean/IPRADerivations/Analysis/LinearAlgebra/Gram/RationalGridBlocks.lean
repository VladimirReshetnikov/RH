import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSchur

/-! # Assembly of a square grid from a row-major list of blocks

Both grid indices and both local coordinates are recovered by division
with remainder. Reading a cell preserves its exact rational code. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalGrid

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open RationalArgmin (subst_rationalEq)
open RationalBlockSchur (blk subst_blk blk_at)
open RationalDivision (rationalEq_of_eq)
open RationalKroneckerProduct (kron_lt_mul lt_factor_right)
open RationalMatrixAlgebra (matEq matEqRow cell_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N i j a b : PTm n}

private def body (F : PTm 2) : PTm 3 :=
  let N := fstT (var 2)
  let h := fstT (sndT (var 2))
  let x := sndT (sndT (var 2))
  cell (inst2 F (N * quo (var 0) h + quo (var 1) h) x) (rem (var 0) h) (rem (var 1) h)

def assemble (F : PTm 2) (N h x : PTm n) :=
  table (body F) (N*h) (N*h) (pairT N (pairT h x))

ipra_subst assemble [subst_table]

theorem assemble_at (F : PTm 2) (N h x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (N*h)) (hj : Γ ⊢[PRAAx] lt j (N*h)) :
    Γ ⊢[PRAAx] cell (assemble F N h x) i j ≐
      cell (inst2 F (N * quo i h + quo j h) x) (rem i h) (rem j h) := by
  refine (table_lookup (body F) (N*h) (N*h) (pairT N (pairT h x)) i j hi hj).eqTrans ?_
  simp only [body,subst_cell,subst_inst2,PTm.subst_add,PTm.subst_mul,rem,quo,subst_ap2,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw* [fst_pair,snd_pair] using [subst_cell,subst_inst2]

theorem read_cell (F : PTm 2) (x h : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (ha : Γ ⊢[PRAAx] lt a h) (hb : Γ ⊢[PRAAx] lt b h) :
    Γ ⊢[PRAAx] cell (blk (assemble F N h x) i j h) a b ≐ cell (inst2 F (N*i+j) x) a b := by
  have row := kron_lt_mul hi ha
  have col := kron_lt_mul hj hb
  have qr := div_mod_unique_at (lt_factor_right row) (.eqRefl (h*i+a)) ha
  have qc := div_mod_unique_at (lt_factor_right col) (.eqRefl (h*j+b)) hb
  refine (blk_at _ _ _ _ _ _ ha hb).eqTrans ((cell_congr (.eqRefl _)
    (congrAdd (mul_comm i h) (.eqRefl _)) (congrAdd (mul_comm j h) (.eqRefl _))).eqTrans
      ((assemble_at F N h x _ _ row col).eqTrans ?_))
  ipra_rw [qr.andE₁,qr.andE₂,qc.andE₁,qc.andE₂] using [subst_cell,subst_inst2]

theorem read (F : PTm 2) (x h : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (blk (assemble F N h x) i j h) (inst2 F (N*i+j) x) h h := by
  unfold matEq matEqRow
  ipra_enter [ha,hb] with [hi,hj] using [subst_assemble,subst_blk,subst_inst2,subst_cell,subst_rationalEq]
  exact rationalEq_of_eq (read_cell F _ _ hi hj ha hb)

#print axioms read_cell
#print axioms read

end LeanProofs.IPRA.Analysis.RationalGrid

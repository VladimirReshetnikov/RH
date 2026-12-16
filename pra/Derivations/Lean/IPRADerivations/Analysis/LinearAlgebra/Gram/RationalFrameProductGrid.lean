import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeList

/-! # Reading a square list of columns as a rectangular matrix -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open RationalArgmin (rationalEq_congr subst_rationalEq)
open RationalKroneckerProduct (kron_lt_mul kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra (matEq matEqRow matEq_at subst_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D : PTm 2} {N h i j k x y : PTm n}

private def gridBody (D : PTm 2) : PTm 3 :=
  let N := fstT (var 2)
  let h := fstT (sndT (var 2))
  let x := sndT (sndT (var 2))
  cell (inst2 D (N * quo (var 0) h + var 1) x) (rem (var 0) h) zero

def grid (D : PTm 2) (N h x : PTm n) :=
  table (gridBody D) (N*h) N (pairT N (pairT h x))

ipra_subst grid [subst_table]

theorem grid_cell (D : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i (N*h)) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (grid D N h x) i j ≐ cell (inst2 D (N * quo i h + j) x) (rem i h) zero := by
  refine (table_lookup (gridBody D) (N*h) N (pairT N (pairT h x)) i j hi hj).eqTrans ?_
  simp only [gridBody,subst_cell,subst_inst2,PTm.subst_add,PTm.subst_mul,PTm.subst_zero,rem,quo,subst_ap2,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw* [fst_pair,snd_pair] using [subst_cell,subst_inst2]

theorem grid_at (D : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] cell (grid D N h x) (h*i+k) j ≐ cell (inst2 D (N*i+j) x) k zero := by
  have row := kron_lt_mul hi hk
  have qr := div_mod_unique_at (lt_factor_right row) (.eqRefl (h*i+k)) hk
  refine (grid_cell D x row hj).eqTrans ?_
  ipra_rw [qr.andE₁,qr.andE₂] using [subst_cell,subst_inst2]

private theorem same_entry {L : PTm n} (eq : Γ ⊢[PRAAx] same D L x y h) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] matEq (inst2 D i x) (inst2 D i y) h one := by
  ipra_elim eq at i with [hi] using [same,subst_matEq,subst_inst2]

theorem grid_same (eq : Γ ⊢[PRAAx] same D (N*N) x y h) :
    Γ ⊢[PRAAx] matEq (grid D N h x) (grid D N h y) (N*h) N := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [eq] using [subst_grid,subst_same,subst_rationalEq,subst_cell]
  have block := same_entry eq (kron_lt_mul (kron_quo_lt hi) hj)
  have hk := (div_mod_at (x := var 1) (lt_factor_right hi)).andE₂
  exact rationalEq_congr (grid_cell D _ hi hj).eqSymm (grid_cell D _ hi hj).eqSymm
    (matEq_at block hk (le_refl one))

#print axioms grid_at
#print axioms grid_same

end LeanProofs.IPRA.Analysis.RationalLatticeBox

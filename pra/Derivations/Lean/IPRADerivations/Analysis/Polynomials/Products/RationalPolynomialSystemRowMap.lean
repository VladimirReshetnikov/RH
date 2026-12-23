import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityTensorDot
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialDualSolver
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialRowAction

/-! # Rational row maps commute with polynomial coefficient systems

Rows of the coefficient system carry a multiplier slot in addition to
the original row. A rational map on the original rows acts separately
on each slot, preserving full column rank whenever the map is injective. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalPolynomialSystem

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalar_dot_zero)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalFullRankSolver (fullColumns full_columns_id_right full_columns_mul full_of_left_inverse left_inverse)
open RationalGaussianEmbedding (embed_congr rational_equal_of_embed)
open RationalKroneckerProduct (matKron subst_matKron dot_id_right_step kron_quo_lt)
open RationalMatrixAlgebra
open RationalPolynomialDot (value subst_value)
open RationalPolynomialMatrix (sample subst_sample)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A V U F b k v d r j i s t m : PTm n}

def rowValues (A V U b k v d r j : PTm n) :=
  Fm.all (value (cell (Syn.shift U) (Syn.shift r) (Syn.shift j)) (Syn.shift d) (var 0) ≐
    scalarDot (matrix (Syn.shift A) (Syn.shift b) (Syn.shift k))
      (sample (Syn.shift V) (Syn.shift d) (Syn.shift k) (Syn.shift v) (var 0))
      (Syn.shift k) (Syn.shift r) (Syn.shift j))

def rowTests (A V U b k v d r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift v) ⟶ rowValues (Syn.shift A) (Syn.shift V) (Syn.shift U)
    (Syn.shift b) (Syn.shift k) (Syn.shift v) (Syn.shift d) (Syn.shift r) (var 0))

def rowMap (A V U b k v d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift b) ⟶ rowTests (Syn.shift A) (Syn.shift V) (Syn.shift U)
    (Syn.shift b) (Syn.shift k) (Syn.shift v) (Syn.shift d) (var 0))

ipra_subst rowValues [Syn.shift_subst,Syn.subst_shift,subst_cell,subst_value,subst_scalarDot,subst_matrix,subst_sample]
ipra_subst rowTests [Syn.shift_subst,Syn.subst_shift,subst_rowValues]
ipra_subst rowMap [Syn.shift_subst,Syn.subst_shift,subst_rowTests]

theorem rowMap_at (h : Γ ⊢[PRAAx] rowMap A V U b k v d)
    (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] rowValues A V U b k v d r j := by
  ipra_elim h at r with [hr] using [rowMap,subst_rowTests] at j with [hj] using [rowTests,subst_rowValues]

private theorem row_prefix_step (A V F : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m)
    (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j v)
    (hs : Γ ⊢[PRAAx] lt s (succ d)) (ht : Γ ⊢[PRAAx] lt t k) :
    let X := matKron A (identityMat (succ d)) b k (succ d) (succ d)
    let total := fun (u : PTm n) => partialSum F m X (b*succ d) (r*succ d+s) V d k v j i (u*succ d)
    (Γ ⊢[PRAAx] slot F m d s i (rowPrefix A V b k v d r j t) ≐ total t) →
    (Γ ⊢[PRAAx] slot F m d s i (rowPrefix A V b k v d r j (succ t)) ≐ total (succ t)) := by
  intro X total ih
  let Y := matrix (system F m V d k v) (k*succ d) (v*m)
  have read := (matrix_lookup (system F m V d k v) _ _ _ _ (index_lt ht hs) (index_lt hj hi)).eqTrans
    (embed_congr (system_entry F V ht hs hj hi))
  exact (row_slot_step F A V d s hm hi hr hj ht).eqTrans
    ((qadd_congr ih (qmul_congr (.eqRefl _) read.eqSymm)).eqTrans
      (dot_id_right_step A Y (j*m+i) hr ht hs).eqSymm)

private theorem row_sum (A V F : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m)
    (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j v)
    (hs : Γ ⊢[PRAAx] lt s (succ d)) (ht : Γ ⊢[PRAAx] le t k) :
    Γ ⊢[PRAAx] slot F m d s i (rowPrefix A V b k v d r j t) ≐
      partialSum F m (matKron A (identityMat (succ d)) b k (succ d) (succ d))
        (b*succ d) (r*succ d+s) V d k v j i (t*succ d) := by
  ipra_induct_upto t using [subst_slot,subst_rowPrefix,subst_partialSum,subst_matKron,subst_identityMat]
  · ipra_rw [zero_mul] using [subst_slot,subst_rowPrefix,subst_partialSum]
    exact (row_slot_zero _ _ _ _ _ _ hm hi hr hj).eqTrans (scalar_dot_zero _ _ _ _).eqSymm
  · ipra_step [ih,hu] with [hm,hi,hr,hj,hs,ht] using
      [subst_slot,subst_rowPrefix,subst_partialSum,subst_matKron,subst_identityMat]
    exact row_prefix_step _ _ _ hm hi hr hj hs (le_trans hu ht) ih

theorem row_map_entry (F : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] rowMap A V U b k v d)
    (hr : Γ ⊢[PRAAx] lt r b) (hs : Γ ⊢[PRAAx] lt s (succ d))
    (hj : Γ ⊢[PRAAx] lt j v) (hi : Γ ⊢[PRAAx] lt i m) :
    let X := matKron A (identityMat (succ d)) b k (succ d) (succ d)
    let Y := matMul X (system F m V d k v) (b*succ d) (k*succ d) (v*m)
    Γ ⊢[PRAAx] rationalEq (cell (system F m U d b v) (r*succ d+s) (j*m+i))
      (cell Y (r*succ d+s) (j*m+i)) := by
  intro X Y
  have eq := rowMap_at h hr hj
  refine rational_equal_of_embed _ _ ((embed_congr (system_entry F U hr hs hj hi)).eqTrans ?_)
  refine Prf.eqTrans (slot_of_values F s (d := d) (P := cell U r j)
    (Q := rowPrefix A V b k v d r j k) hm hi ?_) ((row_sum A V F hm hi hr hj hs (le_refl k)).eqTrans
      (matMul_cell_embedding _ _ _ _ _ _ _ (index_lt hr hs) (index_lt hj hi)).eqSymm)
  unfold rowValues at eq
  ipra_enter with [hr,hj] using [subst_cell,subst_rowPrefix]
  exact eq.allOpen.eqTrans (rowPrefix_value _ _ _ _ _ hr hj).eqSymm

private theorem splitIndex {x p q : PTm n} (hx : Γ ⊢[PRAAx] lt x (p*q)) :
    Γ ⊢[PRAAx] (x ≐ quo x q*q + rem x q) ⋏ lt (rem x q) q := by
  have e := div_mod_at (x := x) (RationalKroneckerProduct.lt_factor_right hx)
  exact .andI (e.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))) e.andE₂

theorem system_row_map (F : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] rowMap A V U b k v d) :
    Γ ⊢[PRAAx] matEq (system F m U d b v)
      (matMul (matKron A (identityMat (succ d)) b k (succ d) (succ d))
        (system F m V d k v) (b*succ d) (k*succ d) (v*m)) (b*succ d) (v*m) := by
  unfold matEq matEqRow
  ipra_enter [hx,hy] with [hm,h] using [subst_rowMap,subst_rationalEq,subst_cell,subst_system,
    subst_matMul,subst_matKron,subst_identityMat]
  have x := splitIndex hx
  have y := splitIndex hy
  exact rationalEq_of_lookups (cell_congr (.eqRefl _) x.andE₁ y.andE₁)
    (cell_congr (.eqRefl _) x.andE₁ y.andE₁)
    (row_map_entry _ hm h (kron_quo_lt hx) x.andE₂ (kron_quo_lt hy) y.andE₂)

theorem regular_of_row_map (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] rowMap A V U b k v d) (hA : Γ ⊢[PRAAx] fullColumns A b k)
    (hV : Γ ⊢[PRAAx] regular F m V d k v) :
    Γ ⊢[PRAAx] regular F m U d b v := by
  have e := system_row_map F hm h
  have f := full_columns_mul (full_columns_id_right (succ d) hA) hV
  exact full_of_left_inverse (matEq_trans (matMul_congr_right _ _ _ _ e) (left_inverse _ _ _ f))

#print axioms rowMap_at
#print axioms row_map_entry
#print axioms system_row_map
#print axioms regular_of_row_map

end LeanProofs.IPRA.Analysis.RationalPolynomialSystem

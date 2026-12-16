import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Select a fixed basis coordinate in a tensor product

The kth column of the map I ⊗ eⱼ is the standard column h*k+j.
Right multiplication by the map thus selects one column from each block. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open private lt_one_eq_zero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalKroneckerProduct (matKron subst_matKron matKron_read matKron_id kron_lt_mul
  kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol subst_stdCol matMul_stdCol colOfMat_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h j k m i : PTm n}

def pick (m h j : PTm n) := matKron (identityMat m) (stdCol h j) m m h one

ipra_subst pick [subst_matKron,subst_identityMat,subst_stdCol]

private theorem pick_at (hi : Γ ⊢[PRAAx] lt i (m*h)) (hk : Γ ⊢[PRAAx] lt k m)
    (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] rationalEq (cell (pick m h j) i k) (cell (identityMat (m*h)) i (h*k+j)) := by
  have qr := div_mod_at (x := i) (lt_factor_right hi)
  have k1 : Γ ⊢[PRAAx] k ≐ one*k+zero := by ipra_ring
  have s := (cell_congr (.eqRefl (pick m h j)) qr.andE₁ k1).eqTrans
    (matKron_read (identityMat m) (stdCol h j) m m h one _ _ k zero
      (kron_quo_lt hi) qr.andE₂ hk (le_refl one))
  have d := (cell_congr (.eqRefl (matKron (identityMat m) (identityMat h) m m h h)) qr.andE₁
    (.eqRefl (h*k+j))).eqTrans (matKron_read _ _ m m h h _ _ k j (kron_quo_lt hi) qr.andE₂ hk hj)
  have e := RationalAlgebra.multiply_congr (.eqRefl (cell (identityMat m) (quo i h) k)) (colOfMat_at (identityMat h) j h _ qr.andE₂)
  exact rationalEq_congr ((s.eqTrans e).eqTrans d.eqSymm).eqSymm (.eqRefl _)
    (matEq_at (matKron_id m h) hi (kron_lt_mul hk hj))

theorem pick_column (hk : Γ ⊢[PRAAx] lt k m) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (matMul (pick m h j) (stdCol m k) (m*h) m one)
      (stdCol (m*h) (h*k+j)) (m*h) one := by
  refine matEq_trans (matMul_stdCol _ _ _ _ hk) ?_
  unfold matEq matEqRow
  ipra_enter [hi,hz] with [hk,hj] using [subst_cell,subst_rationalEq,subst_pick,subst_stdCol,
    RationalStarAlgebraTraceForm.subst_colOfMat]
  ipra_rw [lt_one_eq_zero hz] using [subst_rationalEq,subst_cell]
  exact rationalEq_congr (colOfMat_at _ _ _ _ hi).eqSymm (colOfMat_at _ _ _ _ hi).eqSymm (pick_at hi hk hj)

theorem pick_read {r : PTm n} (A : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hk : Γ ⊢[PRAAx] lt k m)
    (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (pick m h j) r (m*h) m) i k) (cell A i (h*k+j)) := by
  have read := matEq_trans (matEq_symm (matMul_stdCol (matMul A (pick m h j) r (m*h) m) r m k hk))
    (matEq_trans (matMul_assoc A _ _ r (m*h) m one)
      (matEq_trans (matMul_congr_right A r (m*h) one (pick_column hk hj))
        (matMul_stdCol A r (m*h) _ (kron_lt_mul hk hj))))
  exact rationalEq_congr (colOfMat_at _ _ _ _ hi) (colOfMat_at _ _ _ _ hi)
    (matEq_at read hi (le_refl one))

#print axioms pick_read

end LeanProofs.IPRA.Analysis.RationalSplitColumn

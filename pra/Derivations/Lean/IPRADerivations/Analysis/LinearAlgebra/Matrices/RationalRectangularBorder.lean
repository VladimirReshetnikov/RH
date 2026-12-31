import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRealBasis

/-! # Rectangular direct sums and splitting the outer Kronecker identity -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalAlgebra (multiply_congr)
open RationalBlockMatrices (subMat subst_subMat subMat_at)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at)
open RationalLocalDefect (subMat_identityMat_code)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalBlockPartitions

def rectDiag (W Z m r d s : PTm n) :=
  blocks W (zeroMat m s) (zeroMat r d) Z m r d s

ipra_subst rectDiag [subst_blocks,subst_zeroMat]

theorem subMat_identity_cross (m r : PTm n) :
    Γ ⊢[PRAAx] subMat (identityMat (m+r)) zero m m r ≐ zeroMat m r ⋏
      subMat (identityMat (m+r)) m zero r m ≐ zeroMat r m := by
  refine .andI ?_ ?_
  · ipra_table_ext [hi,hj] using [subst_subMat,subst_identityMat,subst_zeroMat]
    ipra_scope [i,j] _ _ shifting [m,r]
    have a := lt_congr (zero_add i).eqSymm (.eqRefl _) hi
    have b := Order.add_lt_add_left m' hj
    have ne := Common.ne_of_lt (lt_of_lt_of_le a (le_add_right m' j))
    exact (subMat_at _ _ _ _ _ _ _ hi hj).eqTrans
      ((identityMat_off _ _ _ (Order.lt_add_right r' a) b ne).eqTrans
        (zeroMat_at _ _ _ _ hi hj).eqSymm)
  · ipra_table_ext [hi,hj] using [subst_subMat,subst_identityMat,subst_zeroMat]
    ipra_scope [i,j] _ _ shifting [m,r]
    have a := Order.add_lt_add_left m' hi
    have b := lt_congr (zero_add j).eqSymm (.eqRefl _) hj
    have ne := Order.ne_symm (Common.ne_of_lt (lt_of_lt_of_le b (le_add_right m' i)))
    exact (subMat_at _ _ _ _ _ _ _ hi hj).eqTrans
      ((identityMat_off _ _ _ a (Order.lt_add_right r' b) ne).eqTrans
        (zeroMat_at _ _ _ _ hi hj).eqSymm)

end RationalBlockPartitions

namespace RationalKroneckerProduct

open RationalBlockPartitions (rectDiag matEq_blocks matEq_blocks_subMat subMat_identity_cross)

private theorem outer_offset (r : PTm n) {i u h : PTm n} (hi : Γ ⊢[PRAAx] lt i (u*h)) :
    Γ ⊢[PRAAx] r*h+i ≐ h*(r+quo i h)+rem i h := by
  have d := div_mod_at (x := i) (lt_factor_right hi)
  exact (congrAdd (.eqRefl (r*h)) d.andE₁).eqTrans (by ipra_ring)

/-- A rectangle of whole blocks is exactly the tensor of a slice of the outer factor. -/
theorem subMat_outer (A B M N h k r c u v : PTm n)
    (hr : Γ ⊢[PRAAx] le (r+u) M) (hc : Γ ⊢[PRAAx] le (c+v) N) :
    Γ ⊢[PRAAx] subMat (matKron A B M N h k) (r*h) (c*k) (u*h) (v*k) ≐
      matKron (subMat A r c u v) B u v h k := by
  ipra_table_ext [hi,hj] with [hr,hc] using [subst_subMat,subst_matKron]
  ipra_scope [i,j] _ _ shifting [r,c]
  have qi := kron_quo_lt hi
  have qj := kron_quo_lt hj
  have ri := (div_mod_at (x := i) (lt_factor_right hi)).andE₂
  have rj := (div_mod_at (x := j) (lt_factor_right hj)).andE₂
  refine (subMat_at _ _ _ _ _ _ _ hi hj).eqTrans ?_
  refine (cell_congr (.eqRefl _) (outer_offset r' hi) (outer_offset c' hj)).eqTrans ?_
  refine (matKron_read _ _ _ _ _ _ _ _ _ _
    (lt_of_lt_of_le (Order.add_lt_add_left r' qi) hr) ri
    (lt_of_lt_of_le (Order.add_lt_add_left c' qj) hc) rj).eqTrans ?_
  exact ((matKron_at _ _ _ _ _ _ _ _ hi hj).eqTrans
    (multiply_congr (subMat_at _ _ _ _ _ _ _ qi qj) (.eqRefl _))).eqSymm

theorem matKron_id_append (B m r h k : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron (identityMat (m+r)) B (m+r) (m+r) h k)
      (rectDiag (matKron (identityMat m) B m m h k) (matKron (identityMat r) B r r h k)
        (m*h) (r*h) (m*k) (r*k)) (m*h+r*h) (m*k+r*k) := by
  have first : Γ ⊢[PRAAx] le (zero+m) (m+r) :=
    le_congr (zero_add m).eqSymm (.eqRefl _) (le_add_right m r)
  have last := le_refl (Γ := Γ) (m+r)
  have cross := subMat_identity_cross (Γ := Γ) m r
  have tl := subMat_outer (identityMat (m+r)) B _ _ h k _ _ _ _ first first
  have tr := subMat_outer (identityMat (m+r)) B _ _ h k _ _ _ _ first last
  have bl := subMat_outer (identityMat (m+r)) B _ _ h k _ _ _ _ last first
  have br := subMat_outer (identityMat (m+r)) B _ _ h k _ _ _ _ last last
  ipra_rw [zero_mul h,zero_mul k,subMat_identityMat_code first] at tl using [subst_subMat,subst_matKron]
  ipra_rw [zero_mul h,cross.andE₁] at tr using [subst_subMat,subst_matKron]
  ipra_rw [zero_mul k,cross.andE₂] at bl using [subst_subMat,subst_matKron]
  ipra_rw [subMat_identityMat_code last] at br using [subst_matKron]
  exact matEq_trans (matEq_blocks_subMat _ (m*h) (r*h) (m*k) (r*k))
    (matEq_blocks (matEq_of_eq tl)
      (matEq_trans (matEq_of_eq tr) (matKron_zero_left B m r h k))
      (matEq_trans (matEq_of_eq bl) (matKron_zero_left B r m h k)) (matEq_of_eq br))

#print axioms subMat_outer
#print axioms matKron_id_append

end RationalKroneckerProduct
end LeanProofs.IPRA.Analysis

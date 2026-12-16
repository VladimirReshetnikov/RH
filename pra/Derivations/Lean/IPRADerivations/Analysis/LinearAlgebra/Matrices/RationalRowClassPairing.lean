import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowClassSupport

/-! # A positive Hilbert–Schmidt pairing detects a common row class -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalRowClass

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat zeroMat_at subst_zeroMat matMul_zero_left matMul_zero_right)
open RationalDivision (rationalEq_refl rationalEq_trans rationalEq_symm rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B G H M N K i j k a b x : PTm n}

variable {c : PTm 2}

open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE rationalLE_congr reflexive)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_zero)
open RationalPositiveDefiniteInverse (ratInv)
open RationalMetricTraceInequalities (hsInner)

private theorem disjoint_at_row (l : Γ ⊢[PRAAx] supported c x a A M N)
    (r : Γ ⊢[PRAAx] supported c x b B M K) (ne : Γ ⊢[PRAAx] neg (a ≐ b))
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j K) (hk : Γ ⊢[PRAAx] lt k M) :
    Γ ⊢[PRAAx] rationalEq (cell (transpose A M N) i k) scalarZero ⋎
      rationalEq (cell B k j) scalarZero := by
  ipra_rcases eq_or_ne (inst2 c k x) a as e | diff with [l,r,ne,hi,hj,hk]
  · exact .orI₂ (zero_at r hk hj (.impI (ne.wk.impE (e.wk.eqSymm.eqTrans Prf.hyp0))))
  exact .orI₁ (rationalEq_trans (rationalEq_of_eq (transpose_lookup _ _ _ _ _ hi hk))
    (zero_at l hk hi diff))

theorem transpose_product_zero (l : Γ ⊢[PRAAx] supported c x a A M N)
    (r : Γ ⊢[PRAAx] supported c x b B M K) (ne : Γ ⊢[PRAAx] neg (a ≐ b)) :
    Γ ⊢[PRAAx] matEq (matMul (transpose A M N) B N M K) (zeroMat N K) N K := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [l,r,ne] using [subst_supported,subst_cell,subst_rationalEq,
    subst_zeroMat,subst_matMul,subst_transpose]
  refine rationalEq_trans (product_zero ?_ hi hj) (rationalEq_of_eq (zeroMat_at _ _ _ _ hi hj).eqSymm)
  unfold disjoint
  ipra_enter [hk] with [l,r,ne,hi,hj] using [subst_supported,subst_cell,subst_rationalEq,
    subst_scalarZero,subst_transpose]
  exact disjoint_at_row l r ne hi hj hk

theorem pairing_zero (H : PTm n) (g : Γ ⊢[PRAAx] blockDiagonal c x G M)
    (l : Γ ⊢[PRAAx] supported c x a A M N) (r : Γ ⊢[PRAAx] supported c x b B M N)
    (ne : Γ ⊢[PRAAx] neg (a ≐ b)) :
    Γ ⊢[PRAAx] hsInner G H A B M N ≐ natCode zero := by
  have z := transpose_product_zero l (supported_mul g r) ne
  let U := ratInv H N
  let V := transpose A M N
  have prod := matEq_trans (matMul_assoc (matMul U V N N M) G B N M M N)
    (matEq_trans (matMul_assoc U V (matMul G B M M N) N N M N)
      (matEq_trans (matMul_congr_right U N N N z) (matMul_zero_right _ _ _ _)))
  exact (matTrace_congr_matEq prod).eqTrans (matTrace_zero N)

theorem eq_of_positive (g : Γ ⊢[PRAAx] blockDiagonal c x G M)
    (l : Γ ⊢[PRAAx] supported c x a A M N) (r : Γ ⊢[PRAAx] supported c x b B M N)
    (hp : Γ ⊢[PRAAx] neg (rationalLE (hsInner G H A B M N) (natCode zero))) :
    Γ ⊢[PRAAx] a ≐ b := by
  ipra_rcases eq_or_ne a b as hit | miss with [hp,g,l,r]
  · exact hit
  have e := pairing_zero H g l r miss
  exact .botE _ (hp.impE (rationalLE_congr e.eqSymm (.eqRefl _) (reflexive _)))

#print axioms transpose_product_zero
#print axioms eq_of_positive

end LeanProofs.IPRA.Analysis.RationalRowClass

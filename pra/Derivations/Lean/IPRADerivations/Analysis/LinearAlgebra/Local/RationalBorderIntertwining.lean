import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntertwiningAt
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRectangularBorder

/-! # Preserving an intertwiner under a rectangular direct sum with a trivial action -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalBlockMatrices (blockDiagMat hcatMat subst_hcatMat hcatMat_left hcatMat_right
  vcatMat subst_vcatMat vcatMat_top vcatMat_bot)
open RationalBlockPartitions (rectDiag blocks_mul_diag matEq_blocks)
open RationalBlockTriangular (zeroMat matMul_zero_left matMul_zero_right matMul_blockDiag_vcat
  matEq_hcatMat matEq_vcatMat)
open RationalDivision (rationalEq_of_eq subtract_congr)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_at subst_matSub)
open RationalPrimeSumFloor (atLeast floor_of_equal subst_atLeast)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k W Z A B C D m r d s : PTm n}

private theorem copy_entry {i j u v : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ab : Γ ⊢[PRAAx] modAt p k A B m d) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d)
    (hu : Γ ⊢[PRAAx] lt u r) (hv : Γ ⊢[PRAAx] lt v s)
    (ca : Γ ⊢[PRAAx] cell C u v ≐ cell A i j) (db : Γ ⊢[PRAAx] cell D u v ≐ cell B i j) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat k) (cell (matSub C D r s) u v) :=
  floor_of_equal _ _ _ _ hp (rationalEq_of_eq ((matSub_at _ _ _ _ _ _ hu hv).eqTrans
    ((subtract_congr ca db).eqTrans (matSub_at _ _ _ _ _ _ hi hj).eqSymm))) (cell_bound ab hi hj)

theorem hcatAt (hp : Γ ⊢[PRAAx] prime p)
    (ab : Γ ⊢[PRAAx] modAt p k A B m d) (cd : Γ ⊢[PRAAx] modAt p k C D m s) :
    Γ ⊢[PRAAx] modAt p k (hcatMat A C m d s) (hcatMat B D m d s) m (d+s) := by
  unfold modAt bound boundRow
  ipra_enter [hi,hj] with [hp,ab,cd] using
    [subst_prime,subst_modAt,subst_hcatMat,subst_matSub,subst_cell,subst_atLeast]
  ipra_scope [_,j] _ _ shifting [d]
  ipra_rcases lt_or_le j d' as lo | high with [hp,hi,hj,ab,cd]
  · exact copy_entry hp ab hi lo hi hj
      (hcatMat_left _ _ _ _ _ _ _ hi lo) (hcatMat_left _ _ _ _ _ _ _ hi lo)
  exact copy_entry hp cd hi (Order.monus_lt_of_le_of_lt_add high hj) hi hj
    (hcatMat_right _ _ _ _ _ _ _ hi high hj) (hcatMat_right _ _ _ _ _ _ _ hi high hj)

theorem vcatAt (hp : Γ ⊢[PRAAx] prime p)
    (ab : Γ ⊢[PRAAx] modAt p k A B m d) (cd : Γ ⊢[PRAAx] modAt p k C D r d) :
    Γ ⊢[PRAAx] modAt p k (vcatMat A C m r d) (vcatMat B D m r d) (m+r) d := by
  unfold modAt bound boundRow
  ipra_enter [hi,hj] with [hp,ab,cd] using
    [subst_prime,subst_modAt,subst_vcatMat,subst_matSub,subst_cell,subst_atLeast]
  ipra_scope [i,_] _ _ shifting [m]
  ipra_rcases lt_or_le i m' as lo | high with [hp,hi,hj,ab,cd]
  · exact copy_entry hp ab lo hj hi hj
      (vcatMat_top _ _ _ _ _ _ _ lo hj) (vcatMat_top _ _ _ _ _ _ _ lo hj)
  exact copy_entry hp cd (Order.monus_lt_of_le_of_lt_add high hi) hj hi hj
    (vcatMat_bot _ _ _ _ _ _ _ high hi hj) (vcatMat_bot _ _ _ _ _ _ _ high hi hj)

theorem intertwines_rows (hp : Γ ⊢[PRAAx] prime p) (rows : Γ ⊢[PRAAx] matEq Z W m d)
    (e : Γ ⊢[PRAAx] intertwinesAt p k W A B m d) :
    Γ ⊢[PRAAx] intertwinesAt p k Z A B m d :=
  congrAt hp e (matMul_congr_left B m d d rows) (matMul_congr_right A m m d (matEq_symm rows))

/-- No integrality or compatibility condition on the added rectangle is needed. -/
theorem intertwines_border (Z r s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] intertwinesAt p k W A B m d) :
    Γ ⊢[PRAAx] intertwinesAt p k (rectDiag W Z m r d s)
      (blockDiagMat A (identityMat r) m r) (blockDiagMat B (identityMat s) d s) (m+r) (d+s) := by
  unfold intertwinesAt at e ⊢
  have first := hcatAt hp e (eqAt hp (matEq_refl (zeroMat m s) m s))
  have a := vcatAt hp first (eqAt hp (matEq_refl (hcatMat (zeroMat r d) Z r d s) r (d+s)))
  refine congrAt hp a ?_ (matEq_symm ?_)
  · exact matEq_trans (blocks_mul_diag _ _ _ _ _ _ m r d s)
      (matEq_blocks (matEq_refl _ _ _) (matMul_zero_left _ _ _ _)
        (matMul_zero_left _ _ _ _) (matMul_id_right Z r s))
  exact matEq_trans (matMul_blockDiag_vcat _ _ _ _ m r (d+s))
    (matEq_vcatMat (matEq_trans (matMul_hcat_right _ _ _ m m d s)
      (matEq_hcatMat (matEq_refl _ _ _) (matMul_zero_right _ _ _ _))) (matMul_id_left _ _ _))

#print axioms hcatAt
#print axioms vcatAt
#print axioms intertwines_rows
#print axioms intertwines_border

end LeanProofs.IPRA.Analysis.RationalMatrixValuation

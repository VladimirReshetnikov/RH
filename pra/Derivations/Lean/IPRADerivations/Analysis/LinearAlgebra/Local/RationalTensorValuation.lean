import IPRADerivations.Analysis.LinearAlgebra.Local.RationalValuationClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSchur

/-! # Entrywise bounds and recovery of a Kronecker factor -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open RationalArgmin (rationalEq)
open RationalBlockSchur (blk blk_at subst_blk blk_matKron)
open RationalDivision (rationalEq_refl)
open RationalGaussianEmbedding (scalarOne)
open RationalKroneckerProduct (matKron subst_matKron matKron_at kron_quo_lt lt_factor_right)
open RationalLocalInversion (scaleMat_congr_matEq scaleMat_one)
open private ipra_lt_mul_add from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSchur
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalPrimeSumFloor (atLeast subst_atLeast floor_of_equal)
open RationalPrimeValuationOrder

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m k r i j p : PTm n} {s t : ZT n}

variable {u v h : PTm n}

theorem tensor_bound (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] bound p A u v s) (b : Γ ⊢[PRAAx] bound p B m k t) :
    Γ ⊢[PRAAx] bound p (matKron A B u v m k) (u*m) (v*k) (s+t) := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,a,b] using [subst_prime,subst_bound,subst_atLeast,subst_cell,subst_matKron]
  ipra_scope [i,j] _ _
  have l := cell_bound a (kron_quo_lt hi) (kron_quo_lt hj)
  have r := cell_bound b (div_mod_at (x := i) (lt_factor_right hi)).andE₂
    (div_mod_at (x := j) (lt_factor_right hj)).andE₂
  exact floor_of_equal _ _ _ _ hp (rationalEq_of_eq (matKron_at _ _ _ _ _ _ _ _ hi hj))
    (atLeast_multiply hp l r)

theorem tensor_integral_left (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integralRect p A u v) (b : Γ ⊢[PRAAx] bound p B m k t) :
    Γ ⊢[PRAAx] bound p (matKron A B u v m k) (u*m) (v*k) t := by
  refine change_bound ?_ (tensor_bound hp (of_integral hp a) b)
  unfold ZT.eq
  ipra_ring

theorem block_bound (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] bound p A (u*h) (v*h) s)
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] bound p (blk A i j h) h h s := by
  unfold bound boundRow
  ipra_enter [hr,hc] with [hp,a,hi,hj] using [subst_prime,subst_bound,subst_atLeast,subst_cell,subst_blk]
  exact floor_of_equal _ _ _ _ hp (rationalEq_of_eq (blk_at _ _ _ _ _ _ hr hc))
    (cell_bound a (ipra_lt_mul_add hi hr) (ipra_lt_mul_add hj hc))

theorem recover_factor (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j v)
    (oneCell : Γ ⊢[PRAAx] rationalEq (cell A i j) scalarOne)
    (b : Γ ⊢[PRAAx] bound p (matKron A B u v h h) (u*h) (v*h) s) :
    Γ ⊢[PRAAx] bound p B h h s := by
  have eq := matEq_trans (blk_matKron A B u v h i j hi hj)
    (matEq_trans (scaleMat_congr_matEq oneCell (matEq_refl B h h)) (scaleMat_one _ _ _))
  exact of_equal hp (matEq_symm eq) (block_bound hp b hi hj)

#print axioms tensor_bound
#print axioms tensor_integral_left
#print axioms recover_factor

end LeanProofs.IPRA.Analysis.RationalMatrixValuation

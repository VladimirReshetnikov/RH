import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicIntegral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKrylovMatrix

/-! # Local integrality of a Krylov matrix

Reading a packed cell recovers the actual code in the successive
matrix product. This preserves the denominator test entry by entry. -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalKrylovMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalCyclicAction (power power_integral)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalMatrixAlgebra
open private body body_at from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKrylovMatrix

variable {n : ℕ} {Γ : List (Fm PTm n)} {p T X d i j : PTm n}

theorem krylov_cell (T X : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (krylov T X d) i j ≐ cell (matMul (power T d j) X d d one) i zero :=
  (RationalColumnList.read body (pairT (pairT T X) d) hi hj).eqTrans
    (cell_congr (body_at T X d j) (.eqRefl i) (.eqRefl zero))

theorem krylov_integral (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] integralRect p T d d) (hx : Γ ⊢[PRAAx] integralRect p X d one) :
    Γ ⊢[PRAAx] integralRect p (krylov T X d) d d := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp,ht,hx] using
    [subst_integral,subst_cell,subst_krylov,subst_prime,subst_integralRect]
  ipra_scope [_,j] sh _
  ipra_rw [krylov_cell (sh T) (sh X) hi hj] using [subst_integral]
  exact integralRect_at (integralRect_matMul _ _ _ _ _ _ hp
    (power_integral _ _ _ j hp ht) hx) hi (le_refl one)

#print axioms krylov_cell
#print axioms krylov_integral

end LeanProofs.IPRA.Analysis.RationalKrylovMatrix

import IPRADerivations.Analysis.LinearAlgebra.Local.RationalValuationProduct

/-! # Signed bounds for denominators of a rational matrix -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open RationalDeterminantPrimeIntegral (subst_integral)
open RationalLocalInversion (clearMatExp subst_clearMatExp clearMatExp_ge)
open RationalPrimeIntegralSum (integral_of_nonnegative)
open RationalPrimeSumFloor (scale_iff)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalPrimeSumFloor (atLeast subst_atLeast floor_of_equal)
open RationalPrimeValuationOrder

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m k r i j p : PTm n} {s t : ZT n}

theorem change_bound (eq : Γ ⊢[PRAAx] s.eq t) (h : Γ ⊢[PRAAx] bound p A m k t) :
    Γ ⊢[PRAAx] bound p A m k s := by
  unfold bound boundRow
  unfold ZT.eq at eq
  ipra_enter [hi,hj] with [eq,h] using [subst_bound,subst_atLeast,subst_cell]
  exact atLeast_congr_bound eq (cell_bound h hi hj)

theorem clear_bound (A m k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] bound p A m k ⟨zero,clearMatExp p A m k⟩ := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp] using [subst_prime,subst_clearMatExp,subst_atLeast,subst_cell]
  ipra_scope [i,j] sh _
  have size := clearMatExp_ge (sh p) (sh A) _ _ i j hi hj
  have base := clearExp_integral (sh p) (cell (sh A) i j) hp
  exact atLeast_mono (le_congr (zero_add _).eqSymm (zero_add _).eqSymm size)
    ((scale_iff _ _ ⟨zero,clearExp (sh p) (cell (sh A) i j)⟩ hp).iffMpr base)

theorem integral_of_bound (hp : Γ ⊢[PRAAx] prime p)
    (wf : Γ ⊢[PRAAx] wellFormedRect A m k)
    (a : Γ ⊢[PRAAx] bound p A m k (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] integralRect p A m k := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp,wf,a] using [subst_prime,subst_wellFormedRect,subst_bound,
    subst_integral,subst_cell]
  exact integral_of_nonnegative _ _ hp (wellFormedRect_at wf hi hj) (cell_bound a hi hj)

#print axioms change_bound
#print axioms clear_bound
#print axioms integral_of_bound

end LeanProofs.IPRA.Analysis.RationalMatrixValuation

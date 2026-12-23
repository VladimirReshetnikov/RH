import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixEntryBounds
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixValuation

/-! # Signed valuation bounds and scalar multiplication

The bound on a rectangular matrix is equivalent to integrality after
multiplying by the inverse prime power. Scaling produces normalized
entries, so the original matrix may have unreduced denominators.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (integralRect integralRectRow integralRect_at subst_integralRect integral_congr)
open RationalMatrixScaling (scaleMat scaleMat_at subst_scaleMat)
open RationalPrimeSumFloor (atLeast subst_atLeast scale_iff floor_of_equal)
open RationalPrimeValuation (ratio subst_ratio value_ratio)
open RationalPrimeValuationOrder (atLeast_congr_bound atLeast_multiply zle_refl)
open RationalProjectorDenominatorTest (matEntryAtLeast ztShift matEntryAtLeast_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A m k c : PTm n} {s t : ZT n}

theorem bound_eq_entry (p A m k : PTm n) (s : ZT n) :
    bound p A m k s = matEntryAtLeast p s A m k := by
  simp only [bound,boundRow,matEntryAtLeast,ztShift,Syn.shift_var,Fin.succ_zero_eq_one]

theorem bound_mono (st : Γ ⊢[PRAAx] zle s t) (a : Γ ⊢[PRAAx] bound p A m k t) :
    Γ ⊢[PRAAx] bound p A m k s := by
  rw [bound_eq_entry] at a ⊢
  exact matEntryAtLeast_mono st a

theorem bound_scale (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] atLeast p s c) (a : Γ ⊢[PRAAx] bound p A m k t) :
    Γ ⊢[PRAAx] bound p (scaleMat c A m k) m k (s+t) := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,b,a] using [subst_prime,subst_bound,subst_atLeast,subst_cell,subst_scaleMat]
  exact floor_of_equal _ _ _ _ hp (rationalEq_of_eq (scaleMat_at _ _ _ _ _ _ hi hj))
    (atLeast_multiply hp b (cell_bound a hi hj))

theorem bound_ratio (s : ZT n) (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] bound p A m k t) :
    Γ ⊢[PRAAx] bound p (scaleMat (ratio p s.pos s.neg) A m k) m k (s+t) :=
  bound_scale hp (atLeast_congr_bound (ZT.eq_symm (value_ratio p s.pos s.neg hp).andE₂)
    (.impI (zle_refl _))) a

theorem integral_of_scaled_bound (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] bound p A m k s) :
    Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p s.neg s.pos) A m k) m k := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp,a] using [subst_prime,subst_bound,subst_integral,
    subst_cell,subst_ratio,subst_scaleMat]
  exact integral_congr (.eqRefl _) (scaleMat_at _ _ _ _ _ _ hi hj).eqSymm
    ((scale_iff _ _ _ hp).iffMp (cell_bound a hi hj))

theorem bound_of_scaled_integral (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p s.neg s.pos) A m k) m k) :
    Γ ⊢[PRAAx] bound p A m k s := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,a] using [subst_prime,subst_integralRect,subst_atLeast,
    subst_cell,subst_ratio,subst_scaleMat]
  exact (scale_iff _ _ _ hp).iffMpr
    (integral_congr (.eqRefl _) (scaleMat_at _ _ _ _ _ _ hi hj) (integralRect_at a hi hj))

#print axioms bound_mono
#print axioms bound_scale
#print axioms bound_ratio
#print axioms integral_of_scaled_bound
#print axioms bound_of_scaled_integral

end LeanProofs.IPRA.Analysis.RationalMatrixValuation

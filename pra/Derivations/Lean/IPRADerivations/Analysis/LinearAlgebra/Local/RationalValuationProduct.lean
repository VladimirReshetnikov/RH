import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixValuation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalSmith

/-! # Integral changes of coordinates preserve signed valuation bounds -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalLocalSmith
open RationalMatrixAlgebra
open RationalPrimeSumFloor (subst_atLeast floor_of_equal)
open RationalPrimeValuationOrder

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m k r p : PTm n} {s : ZT n}

theorem of_equal (hp : Γ ⊢[PRAAx] prime p) (eq : Γ ⊢[PRAAx] matEq A B m k)
    (b : Γ ⊢[PRAAx] bound p B m k s) : Γ ⊢[PRAAx] bound p A m k s := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,eq,b] using [subst_prime,subst_matEq,subst_bound,subst_atLeast,subst_cell]
  exact floor_of_equal _ _ _ _ hp (matEq_at eq hi hj) (cell_bound b hi hj)

theorem of_integral (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] integralRect p A m k) :
    Γ ⊢[PRAAx] bound p A m k (ZT.ofNat zero) := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,a] using [subst_prime,subst_integralRect,subst_atLeast,subst_cell]
  exact atLeast_zero_of_integral hp (integralRect_at a hi hj)

theorem integral_left (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] integralRect p A m k)
    (b : Γ ⊢[PRAAx] bound p B k r s) :
    Γ ⊢[PRAAx] bound p (matMul A B m k r) m r s := by
  have h := product hp (of_integral hp a) b
  unfold bound boundRow
  ipra_enter [hi,hj] with [h] using [subst_matMul,subst_bound,subst_atLeast,subst_cell]
  refine atLeast_congr_bound ?_ (cell_bound h hi hj)
  unfold ZT.eq
  ipra_ring

theorem integral_right (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] bound p A m k s)
    (b : Γ ⊢[PRAAx] integralRect p B k r) :
    Γ ⊢[PRAAx] bound p (matMul A B m k r) m r s := by
  have h := product hp a (of_integral hp b)
  unfold bound boundRow
  ipra_enter [hi,hj] with [h] using [subst_matMul,subst_bound,subst_atLeast,subst_cell]
  refine atLeast_congr_bound ?_ (cell_bound h hi hj)
  unfold ZT.eq
  ipra_ring

theorem recover_left {U V : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] unimodular p U V m)
    (h : Γ ⊢[PRAAx] bound p (matMul U A m m k) m k s) :
    Γ ⊢[PRAAx] bound p A m k s := by
  refine of_equal hp ?_ (integral_left hp u.andE₂.andE₁ h)
  exact matEq_symm (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ u.andE₂.andE₂.andE₂) (matMul_id_left _ _ _)))

theorem recover_right {U V : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] unimodular p U V k)
    (h : Γ ⊢[PRAAx] bound p (matMul A U m k k) m k s) :
    Γ ⊢[PRAAx] bound p A m k s := by
  refine of_equal hp ?_ (integral_right hp h u.andE₂.andE₁)
  exact matEq_symm (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right _ _ _ _ u.andE₂.andE₂.andE₁) (matMul_id_right _ _ _)))

theorem smith_bound (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] integralRect p A m k) :
    (Γ ⊢[PRAAx] bound p (smithS p A m k) m k s) ↔ (Γ ⊢[PRAAx] bound p A m k s) := by
  have L := local_smith_unimodular_left _ _ _ _ hp a
  have R := local_smith_unimodular_right _ _ _ _ hp a
  have eq := local_smith_factorization _ _ _ _ hp a
  constructor
  · intro h
    exact recover_left hp L (recover_right hp R (of_equal hp (matEq_symm eq) h))
  · intro h
    exact of_equal hp eq (integral_right hp (integral_left hp L.andE₁ h) R.andE₁)

#print axioms smith_bound
#print axioms recover_left
#print axioms recover_right
#print axioms of_equal
#print axioms integral_left
#print axioms integral_right

end LeanProofs.IPRA.Analysis.RationalMatrixValuation

import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearPrecision
import IPRADerivations.Core.Conjunction

/-! # A congruence preserved by a fractional shear

Control X, MX, XM and MXM to the same precision. When M² = 0,
conjugation by either I + M or I − M gives integral linear
combinations of these four matrices. If pᵃM is p-integral,
two extra blocks of a digits on X suffice for all four bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 24800

namespace LeanProofs.IPRA.Analysis

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalRadicalConjugacy (shear)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k e m r t M X : PTm n}

namespace RationalMatrixValuation

theorem bound_lower_nat (le : Γ ⊢[PRAAx] le k e)
    (h : Γ ⊢[PRAAx] bound p X m r (ZT.ofNat e)) :
    Γ ⊢[PRAAx] bound p X m r (ZT.ofNat k) :=
  bound_mono (le_congr (add_zero _).eqSymm (add_zero _).eqSymm le) h

theorem bound_left_cleared (hp : Γ ⊢[PRAAx] prime p)
    (ic : Γ ⊢[PRAAx] integralRect p (scaleMat (natCode (pw p a)) M t m) t m)
    (h : Γ ⊢[PRAAx] bound p X m r (ZT.ofNat (a+k))) :
    Γ ⊢[PRAAx] bound p (matMul M X t m r) t r (ZT.ofNat k) :=
  cancel_power_bound (e := a) hp
    (of_equal hp (matEq_symm (scaleMat_mul_right _ _ _ _ _ _)) (integral_left hp ic h))

theorem bound_right_cleared (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] bound p X r m (ZT.ofNat (a+k)))
    (ic : Γ ⊢[PRAAx] integralRect p (scaleMat (natCode (pw p a)) M m t) m t) :
    Γ ⊢[PRAAx] bound p (matMul X M r m t) r t (ZT.ofNat k) :=
  cancel_power_bound (e := a) hp
    (of_equal hp (matEq_symm (scaleMat_mul_left _ _ _ _ _ _)) (integral_right hp h ic))

#print axioms bound_lower_nat
#print axioms bound_left_cleared
#print axioms bound_right_cleared

end RationalMatrixValuation

namespace RationalSlicedFrame

open RationalMatrixValuation

def neighborhood (p k M X m : PTm n) :=
  let s := ZT.ofNat k
  bound p X m m s ⋏
    bound p (matMul M X m m m) m m s ⋏
    bound p (matMul X M m m m) m m s ⋏
    bound p (matMul (matMul M X m m m) M m m m) m m s

ipra_subst neighborhood [subst_bound,subst_matMul]

theorem neighborhood.of_bound (hp : Γ ⊢[PRAAx] prime p)
    (ic : Γ ⊢[PRAAx] integralRect p (clearPower p a M m) m m)
    (h : Γ ⊢[PRAAx] bound p X m m (ZT.ofNat (a+(a+k)))) :
    Γ ⊢[PRAAx] neighborhood p k M X m := by
  unfold clearPower at ic
  have mx := bound_left_cleared hp ic h
  have xm := bound_right_cleared hp h ic
  have lo := le_add_left (Γ := Γ) k a
  exact ipra_and [bound_lower_nat (le_trans lo (le_add_left _ a)) h,
    bound_lower_nat lo mx, bound_lower_nat lo xm, bound_right_cleared hp mx ic]

theorem neighborhood.move (hp : Γ ⊢[PRAAx] prime p)
    (sq : Γ ⊢[PRAAx] matEq (matMul M M m m m) (zeroMat m m) m m)
    (h : Γ ⊢[PRAAx] neighborhood p k M X m) :
    Γ ⊢[PRAAx] neighborhood p k M (movedAction X M m) m := by
  ipra_obtain ⟨x,l,r,t⟩ := h
  unfold neighborhood movedAction shear complement
  refine .andI (of_equal hp ?_ (sum_bound hp (difference hp x r) (difference hp l t)))
    (.andI (of_equal hp ?_ (difference hp l t))
      (.andI (of_equal hp ?_ (sum_bound hp r t)) (of_equal hp ?_ t)))
  all_goals ipra_mat_expr [sq]

theorem neighborhood.unmove (hp : Γ ⊢[PRAAx] prime p)
    (sq : Γ ⊢[PRAAx] matEq (matMul M M m m m) (zeroMat m m) m m)
    (h : Γ ⊢[PRAAx] neighborhood p k M X m) :
    Γ ⊢[PRAAx] neighborhood p k M
      (matMul (matMul (complement M m) X m m m) (shear M m) m m m) m := by
  ipra_obtain ⟨x,l,r,t⟩ := h
  unfold neighborhood shear complement
  refine .andI (of_equal hp ?_ (sum_bound hp (difference hp x l) (difference hp r t)))
    (.andI (of_equal hp ?_ (sum_bound hp l t))
      (.andI (of_equal hp ?_ (difference hp r t)) (of_equal hp ?_ t)))
  all_goals ipra_mat_expr [sq]

#print axioms neighborhood.of_bound
#print axioms neighborhood.move
#print axioms neighborhood.unmove

end RationalSlicedFrame

end LeanProofs.IPRA.Analysis

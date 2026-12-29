import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameMaps

/-! # A transition on the fixed sublattices of two local frames

For a map G from the second frame to the first, the row U G P' is
(U G X) Y + p^a U G Z V. Divisibility of the original corner U G X
by p^a therefore suffices for integrality in the scaled frames.
The lower corner loses a digits and the diagonal blocks are unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalDivision (rationalEq_refl)
open RationalLocalModuleLength (pInvPow)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_right)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_congr_matEq scaleMat_comm)
open RationalMatrixValuation
open RationalRadicalConjugacy (compress)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a k e i A m b r B C D U l j A' c t X Y Z V K G : PTm n}

theorem frameScale_row_bound (hp : Γ ⊢[PRAAx] prime p)
    (y : Γ ⊢[PRAAx] plane p l j A' m c t X Y Z V)
    (ik : Γ ⊢[PRAAx] integralRect p K r m)
    (corner : Γ ⊢[PRAAx] bound p (matMul K X r m c) r c (ZT.ofNat (a+k))) :
    let Q := frameScale (natCode (pw p a)) X Y Z V m c t
    Γ ⊢[PRAAx] bound p (matMul K Q r m m) r m (ZT.ofNat a) := by
  unfold plane at y
  ipra_obtain ⟨_,iy,iz,iv,_⟩ := y
  have small : Γ ⊢[PRAAx] bound p (matMul K X r m c) r c (ZT.ofNat a) :=
    bound_mono (le_congr (add_zero _).eqSymm (add_zero _).eqSymm (le_add_right a k)) corner
  have h := scaled_bound a hp (integralRect_matMul _ _ _ _ _ _ hp ik
    (integralRect_matMul _ _ _ _ _ _ hp iz iv))
  ipra_rw [pPow_code] at h using [subst_bound,subst_scaleMat]
  refine of_equal hp ?_ (sum_bound hp (integral_right hp small iy) h)
  exact matEq_trans (matMul_add_right _ _ _ _ _ _)
    (matAdd_congr_matEq (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (scaleMat_mul_left _ _ _ _ _ _))

theorem frameScale_pull_integral (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (ig : Γ ⊢[PRAAx] integralRect p G m m)
    (row : Γ ⊢[PRAAx] bound p (matMul U G r m m) r m (ZT.ofNat a)) :
    let R := frameScale (pInvPow p a) B C D U m b r
    Γ ⊢[PRAAx] integralRect p (matMul R G m m m) m m := by
  intro R
  unfold plane at x
  ipra_obtain ⟨ib,ic,id,_⟩ := x
  have low := change_bound (s := ZT.ofNat (a+zero)) (by unfold ZT.eq; ipra_ring) row
  have top := integralRect_matMul _ _ _ _ _ _ hp (integralRect_matMul _ _ _ _ _ _ hp ib ic) ig
  refine integral_of_bound hp (wellFormedRect_matMul _ _ _ _ _)
    (of_equal hp ?_ (sum_bound hp (of_integral hp top) (integral_left hp id (divide_power_bound hp low))))
  unfold R frameScale
  ipra_mat_expr

theorem frameScale_transition (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (y : Γ ⊢[PRAAx] plane p l j A' m c t X Y Z V)
    (g : Γ ⊢[PRAAx] respects p (a+k) m r c U X G) :
    let R := frameScale (pInvPow p a) B C D U m b r
    let Q := frameScale (natCode (pw p a)) X Y Z V m c t
    let J := matMul R (matMul G Q m m m) m m m
    Γ ⊢[PRAAx] respects p k m r c U X J := by
  intro R Q J
  have ur := (frameScale_actions (pInvPow p a) x).andE₂.andE₂.andE₂
  have qx := (frameScale_actions (natCode (pw p a)) y).andE₁
  have igq := integralRect_matMul _ _ _ _ _ _ hp g.andE₁ (frameScale_integral a hp y)
  have f := x
  unfold plane at f
  ipra_obtain ⟨_,_,_,iu,_⟩ := f
  have row := frameScale_row_bound hp y (integralRect_matMul _ _ _ _ _ _ hp iu g.andE₁) g.andE₂
  refine .andI (frameScale_pull_integral hp x igq
    (of_equal hp (matEq_symm (matMul_assoc U G Q r m m m)) row))
    (of_equal hp ?_ (divide_power_bound hp g.andE₂))
  unfold J compress
  ipra_mat_expr [ur,qx]

theorem frameScale_diagonal (a G : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (y : Γ ⊢[PRAAx] plane p l j A' m c t X Y Z V) :
    let R := frameScale (pInvPow p a) B C D U m b r
    let Q := frameScale (natCode (pw p a)) X Y Z V m c t
    let J := matMul R (matMul G Q m m m) m m m
    Γ ⊢[PRAAx] matEq (compress C X J m b c) (compress C X G m b c) b c ⋏
      matEq (compress U Z J m r t) (compress U Z G m r t) r t := by
  intro R Q J
  ipra_obtain ⟨_,_,cr,ur⟩ := frameScale_actions (pInvPow p a) x
  ipra_obtain ⟨qx,qz,_⟩ := frameScale_actions (natCode (pw p a)) y
  refine .andI ?_ ?_
  · unfold J compress
    ipra_mat_mul [cr,qx]
  · have left : Γ ⊢[PRAAx] matEq (matMul U J r m m)
        (scaleMat (pInvPow p a) (matMul U (matMul G Q m m m) r m m) r m) r m := by
      unfold J
      ipra_mat_expr [ur]
    have right : Γ ⊢[PRAAx] matEq (compress U Z (matMul G Q m m m) m r t)
        (scaleMat (natCode (pw p a)) (compress U Z G m r t) r t) r t := by
      unfold compress
      ipra_mat_expr [qz]
    refine matEq_trans (matMul_congr_left Z r m t left) (matEq_trans (scaleMat_mul_right _ _ _ _ _ _) ?_)
    exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) right)
      (matEq_trans (scaleMat_comm _ _ _ _ _) (clear_power_inverse a _ r t hp))

#print axioms frameScale_row_bound
#print axioms frameScale_pull_integral
#print axioms frameScale_transition
#print axioms frameScale_diagonal

end LeanProofs.IPRA.Analysis.RationalSlicedFrame

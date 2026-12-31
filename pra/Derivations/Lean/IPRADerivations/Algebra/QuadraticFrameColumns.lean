import IPRADerivations.Algebra.QuadraticMatrixSlots

/-! # Columns of a two-sided quadratic matrix action

The parameter t selects the input matrix Xₜ. Both outer matrices
are fixed across the columns. Each column lists the entries of
A (Xₜ B) in slot order, with R coefficients in each slot. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frameArgs (T U V R x p t : PTm n) :=
  let a := -ZT.ofNat T
  let b := ZT.ofNat one
  let z := pairT p x
  mulArgs a b (U*R) z (mulArgs a b (V*R) (pairT p (pairT t x)) z)

private def frameCell (A X B : QBody) : QT 8 :=
  let r := quo (var 1) (var 6)
  let k := rem (var 1) (var 6)
  let i := quo r (var 5)
  let j := rem r (var 5)
  let q := frameArgs (var 3) (var 4) (var 5) (var 6) (var 7) (var 2) (var 0)
  (A.mul (X.mul B)).cell (i*var 6+k) j q

def frameColumns (A X B : QBody) := bundle (frameCell A X B)

theorem frame_columns_read (A X B : QBody) (T U V R x p r t : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((frameColumns A X B).cell r t (pairT p (slotArgs T U V R x)))
      ((A.mul (X.mul B)).cell (quo (quo r R) V*R+rem r R) (rem (quo r R) V)
        (frameArgs T U V R x p t)) := by
  have h := bundle_at (Γ := Γ) (frameCell A X B) t ![r,p,T,U,V,R,x]
  simp only [frameCell,cell,val,frameArgs,mulArgs,subst_args,ZT.subst_neg,ZT.subst_ofNat,
    one,PTm.subst_succ,PTm.subst_zero,PTm.subst_mul,PTm.subst_add,quo,rem,subst_ap2,
    subst_pairT,ZB.subst_val] at h
  exact h

theorem frame_columns_at (A X B : QBody) (T U V R x p i j k t : PTm n)
    (hj : Γ ⊢[PRAAx] lt j V) (hk : Γ ⊢[PRAAx] lt k R) :
    Γ ⊢[PRAAx] QT.eqFm ((frameColumns A X B).cell ((i*V+j)*R+k) t (pairT p (slotArgs T U V R x)))
      (twoSided A X B (-ZT.ofNat T) (ZT.ofNat one) (U*R) (V*R) (i*R+k) j
        (pairT p x) (pairT p (pairT t x)) (pairT p x)) := by
  have hr := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hk)
  have hv := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)
  have e := div_mod_unique_at hr (congrAdd (mul_comm (i*V+j) R) (.eqRefl k)) hk
  have f := div_mod_unique_at hv (e.andE₁.eqTrans (congrAdd (mul_comm i V) (.eqRefl j))) hj
  have u := frame_columns_read (Γ := Γ) A X B T U V R x p ((i*V+j)*R+k) t
  have v := (A.mul (X.mul B)).cell_congr (frameArgs T U V R x p t)
    (congrAdd (congrMul f.andE₁ (.eqRefl R)) e.andE₂) f.andE₂
  apply QT.derive (-ZT.ofNat T) (ZT.ofNat one)
  refine (QT.toQ_eq _ _ u).trans ((QT.toQ_eq _ _ v).trans ?_)
  exact QT.toQ_eq _ _ (A.mul_at (X.mul B) _ _ _ _ _ _ _)

#print axioms frame_columns_read
#print axioms frame_columns_at

end LeanProofs.IPRA.QBody

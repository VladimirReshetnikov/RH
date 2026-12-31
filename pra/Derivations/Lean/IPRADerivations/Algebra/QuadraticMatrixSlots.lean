import IPRADerivations.Algebra.QuadraticTwoSided
import IPRADerivations.Foundations.SignedRowMajor

/-! # Reading a two-sided matrix product in blocks

Each of the U × V output slots takes R consecutive rows of A (X B)
at a fixed column. The matrices have respective sizes UR × UR,
UR × VR and VR × V. A parameter p selects a common local input.
The order is β² = β − T. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slotArgs (T U V R x : PTm n) := pairT T (pairT U (pairT V (pairT R x)))

def pointArgs (T U V R p x : PTm n) :=
  let a := -ZT.ofNat T
  let b := ZT.ofNat one
  let z := pairT p x
  mulArgs a b (U*R) z (mulArgs a b (V*R) z z)

def slotBody (A X B : QBody) : QT 8 :=
  let i := quo (var 1) (var 5)
  let j := rem (var 1) (var 5)
  let q := pointArgs (var 3) (var 4) (var 5) (var 6) (var 2) (var 7)
  (A.mul (X.mul B)).cell (i*var 6+var 0) j q

def slots (A X B : QBody) := bundle (slotBody A X B)

def moved (A X B : QBody) (T U V R p x i j k : PTm n) :=
  let z := pairT p x
  twoSided A X B (-ZT.ofNat T) (ZT.ofNat one) (U*R) (V*R) (i*R+k) j z z z

theorem slots_read (A X B : QBody) (T U V R p x t k : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((slots A X B).cell t k (pairT p (slotArgs T U V R x)))
      ((A.mul (X.mul B)).cell (quo t V*R+k) (rem t V) (pointArgs T U V R p x)) := by
  have h := bundle_at (Γ := Γ) (slotBody A X B) k ![t,p,T,U,V,R,x]
  simp only [slotBody,cell,val,pointArgs,mulArgs,subst_args,ZT.subst_neg,ZT.subst_ofNat,
    one,PTm.subst_succ,PTm.subst_zero,PTm.subst_mul,PTm.subst_add,quo,rem,subst_ap2,
    subst_pairT,ZB.subst_val] at h
  exact h

theorem cell_congr (F : QBody) {i j x y : PTm n} (p : PTm n)
    (hi : Γ ⊢[PRAAx] i ≐ x) (hj : Γ ⊢[PRAAx] j ≐ y) :
    Γ ⊢[PRAAx] QT.eqFm (F.cell i j p) (F.cell x y p) := by
  have e := congrPairT hi (Prf.eqRefl p)
  exact .andI (ZT.derive (ZB.toZ_val_congr F.re hj e)) (ZT.derive (ZB.toZ_val_congr F.im hj e))

theorem slots_at (A X B : QBody) (T U V R p x i j k : PTm n) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] QT.eqFm ((slots A X B).cell (i*V+j) k (pairT p (slotArgs T U V R x)))
      (moved A X B T U V R p x i j k) := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)
  have e := div_mod_unique_at pos (congrAdd (mul_comm i V) (.eqRefl j)) hj
  have u := slots_read (Γ := Γ) A X B T U V R p x (i*V+j) k
  have v := (A.mul (X.mul B)).cell_congr (pointArgs T U V R p x)
    (congrAdd (congrMul e.andE₁ (.eqRefl R)) (.eqRefl k)) e.andE₂
  apply QT.derive (-ZT.ofNat T) (ZT.ofNat one)
  refine (QT.toQ_eq _ _ u).trans ((QT.toQ_eq _ _ v).trans ?_)
  exact QT.toQ_eq _ _ (A.mul_at (X.mul B) _ _ _ _ _ _ _)

#print axioms slots_read
#print axioms cell_congr
#print axioms slots_at

end LeanProofs.IPRA.QBody

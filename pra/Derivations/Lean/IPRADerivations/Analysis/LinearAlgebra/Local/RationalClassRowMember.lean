import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRow

/-! # Class row summands at a common word bound

Each active class contributes its member count, extended by zero
to the common width. An inactive address contributes nothing. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (lt_bit_one_iff lt_bit_zero_of_le)
open RationalGaugeMinimum (balanceBound)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D v i k : PTm n}

theorem rowLimit_le_wordLimit (v : PTm n) (ord : Γ ⊢[PRAAx] orderData E e d D)
    (on : Γ ⊢[PRAAx] classBit E e d D i ≐ one) :
    Γ ⊢[PRAAx] le (rowLimit d (balanceBound d D e) v (classBasis d D i)) (wordLimit e d D v) :=
  pw_le_pw d (mul_le_mul_left _ (class_entry ord on).andE₂.andE₂)

theorem classRow_member {Δ : List (Fm PTm 1)} {E e d D v i k : PTm 1}
    (on : Δ ⊢[PRAAx] classBit E e d D i ≐ one)
    (hk : Δ ⊢[PRAAx] lt k (rowLimit d (balanceBound d D e) v (classBasis d D i))) :
    Δ ⊢[PRAAx] classRow E e d D v i k ≐
      inst2 (memberRows E e d D (balanceBound d D e) v (classBasis d D i)) k (var 0) := by
  unfold memberRows
  rw [memberGrid_at]
  exact (mul_eq_of_left_one (b := blockBit E e d D (classBasis d D i) v k) on).eqTrans
    (mul_eq_of_left_one ((lt_bit_one_iff _ _).iffMpr hk))

theorem classRow_tail (E : PTm n)
    (hk : Γ ⊢[PRAAx] le (rowLimit d (balanceBound d D e) v (classBasis d D i)) k) :
    Γ ⊢[PRAAx] classRow E e d D v i k ≐ zero :=
  mul_eq_zero_of_right (mul_eq_zero_of_left (lt_bit_zero_of_le hk))

theorem classRow_inactive (v k : PTm n) (off : Γ ⊢[PRAAx] classBit E e d D i ≐ zero) :
    Γ ⊢[PRAAx] classRow E e d D v i k ≐ zero :=
  mul_eq_zero_of_left off

#print axioms rowLimit_le_wordLimit
#print axioms classRow_member
#print axioms classRow_tail
#print axioms classRow_inactive

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

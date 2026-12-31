import IPRADerivations.Algebra.QuadraticRows
import IPRADerivations.Foundations.SignedRowMajor

/-! # Changing signs of columns of a quadratic polynomial matrix

The polynomial in position (i,j) occupies row i U + j of the
coefficient array. A single sign applies to all its coefficients.
A zero in the mask selects a negative column, and any other
value selects a positive column. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def signedBody (σ : ZB) (A : QBody) (size : PTm 2) : QT 4 :=
  let j := rem (var 1) (inst2 size zero (var 3))
  scale (σ.val j (var 3)) (A.cell (var 1) (var 0) (pairT (var 2) (var 3)))

def signedColumns (σ : ZB) (A : QBody) (size : PTm 2) := bundle (signedBody σ A size)

theorem signed_columns_at (σ : ZB) (A : QBody) (size : PTm 2) (U p x i j h : PTm n)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] QT.eqFm ((signedColumns σ A size).cell (i*U+j) h (pairT p x))
      (scale (σ.val j x) (A.cell (i*U+j) h (pairT p x))) := by
  have e := bundle_at (Γ := Γ) (signedBody σ A size) h ![i*U+j,p,x]
  simp only [signedBody,scale,cell,val,ZT.subst_mul,ZB.subst_val,rem,subst_ap2,subst_inst2,
    PTm.subst_zero,subst_pairT] at e
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)
  have d := div_mod_unique_at pos (congrAdd (mul_comm i U) (.eqRefl j)) hj
  have r := (congrAp2 remF (.eqRefl (i*U+j)) hu).eqTrans d.andE₂
  refine .andI (ZT.eq_trans e.andE₁ ?_) (ZT.eq_trans e.andE₂ ?_) <;> apply ZT.derive <;>
    simp only [scale,cell,val,ZT.toZ_mul] <;>
    exact congrArg (· * _) (ZB.toZ_val_congr σ r (.eqRefl x))

def signs (f : ZB) (U x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift U) ⟶
    ZT.eq (f.val (var 0) (Syn.shift x) * f.val (var 0) (Syn.shift x)) (ZT.ofNat one))

ipra_subst signs [ZT.subst_eq,ZT.subst_mul,ZB.subst_val,ZT.subst_ofNat]

theorem sign_at (σ : ZB) (U x j : PTm n)
    (g : Γ ⊢[PRAAx] signs σ U x) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] ZT.eq (σ.val j x * σ.val j x) (ZT.ofNat one) := by
  ipra_elim g at j with [hj] using [signs,ZT.subst_eq,ZT.subst_mul,ZB.subst_val,ZT.subst_ofNat]

def signature (r : PTm 2) : ZB := ⟨monus one (eqb r zero),eqb r zero⟩

private theorem signature_read (r : PTm 2) (j x : PTm n) :
    (signature r).val j x =
      ⟨monus one (eqb (inst2 r j x) zero),eqb (inst2 r j x) zero⟩ := by
  simp only [signature,ZB.val,inst2,PTm.subst_monus,one,PTm.subst_succ,PTm.subst_zero,subst_eqb]

theorem signature_positive (r : PTm 2) (j x : PTm n) (h : Γ ⊢[PRAAx] neg (inst2 r j x ≐ zero)) :
    Γ ⊢[PRAAx] ZT.eq ((signature r).val j x) (ZT.ofNat one) := by
  rw [signature_read]
  have e := eqb_of_ne h
  exact congrAdd ((congrMonus (.eqRefl one) e).eqTrans (monus_zero one)) e.eqSymm

theorem signature_negative (r : PTm 2) (j x : PTm n) (h : Γ ⊢[PRAAx] inst2 r j x ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq ((signature r).val j x) (-ZT.ofNat one) := by
  rw [signature_read]
  have e := eqb_of_eq h
  exact congrAdd ((congrMonus (.eqRefl one) e).eqTrans (monus_self one)) e.eqSymm

theorem signature_signs (r : PTm 2) (U x : PTm n) : Γ ⊢[PRAAx] signs (signature r) U x := by
  refine .allImpI ?_
  ipra_scope j sh Δ
  ipra_rcases eq_or_ne (inst2 r j (sh x)) zero as hi | hi
  · apply ZT.derive
    rw [ZT.toZ_mul,ZT.toZ_eq (signature_negative r _ _ hi)]
    simp [ZT.toZ_ofNat]
  · apply ZT.derive
    rw [ZT.toZ_mul,ZT.toZ_eq (signature_positive r _ _ hi)]
    simp [ZT.toZ_ofNat]

#print axioms signed_columns_at
#print axioms sign_at
#print axioms signature_positive
#print axioms signature_negative
#print axioms signature_signs

end LeanProofs.IPRA.QBody

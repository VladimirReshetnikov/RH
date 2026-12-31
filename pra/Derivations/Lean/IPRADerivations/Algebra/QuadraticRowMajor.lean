import IPRADerivations.Algebra.QuadraticInterpolationColumn
import IPRADerivations.Foundations.SignedRowMajor

/-! # Principal divisibility of a rectangular array

A single test on the concatenated column of length L N succeeds exactly
when each of the L rows of length N passes. The program w supplies the
argument of each row and can vary with the row number. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra
open LeanProofs.IPRA.ZB (rowMajor rowMajor_at rowMajor_index rowMajor_read)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row_of_major (f g : ZB) (w : PTm 2) (a b : ZT n) (η : QT n) (K L N x j : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hj : Γ ⊢[PRAAx] lt j L)
    (h : Γ ⊢[PRAAx] le one (principalBit (rowMajor f w) (rowMajor g w) a b η K (L*N) (pairT N x))) :
    Γ ⊢[PRAAx] le one (principalBit f g a b η K N (inst2 w j x)) := by
  refine (column_test f g a b η K N _ hk).iffMpr (.allImpI ?_)
  have h' := shifted_bit _ _ _ _ _ _ _ _ h
  have p := (Order.shift_one_le hk).wk (ψ := lt (var 0) (Syn.shift N))
  have t := Order.mul_add_lt_mul (Order.shift_lt hj).wk (Prf.hyp0 (φ := lt (var 0) (Syn.shift N)))
  simp only [Syn.shift,PTm.subst_mul,subst_inst2,subst_pairT] at h' t p ⊢
  exact (test_congr _ _ _ _ _ _ p (.andI (rowMajor_at f w _ _ _ _ Prf.hyp0)
    (rowMajor_at g w _ _ _ _ Prf.hyp0))).iffMp (principal_at _ _ _ _ _ _ _ _ _ p t h'.wk)

private theorem liftZ_eq (z : ZT n) :
    liftZ z = ⟨Syn.shift z.pos, Syn.shift z.neg⟩ := rfl

def eachRow (f g : ZB) (w : PTm 2) (a b u v : ZT n) (K L N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ le one (principalBit f g (liftZ a) (liftZ b) (liftQ ⟨u,v⟩)
    (Syn.shift K) (Syn.shift N) (inst2 w (var 0) (Syn.shift x))))

private theorem subst_liftZ_up {m : ℕ} (σ : Fin n → PTm m) (a : ZT n) :
    (liftZ a).subst (Syn.up σ) = liftZ (a.subst σ) := by
  simp only [liftZ_eq,ZT.subst,Syn.subst_up_shift]

ipra_subst eachRow [subst_principalBit,subst_inst2,liftQ,subst_liftZ_up]

theorem major_entry (f g : ZB) (w : PTm 2) (a b : ZT n) (η : QT n) (K L N x t : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (ht : Γ ⊢[PRAAx] lt t (L*N))
    (h : Γ ⊢[PRAAx] eachRow f g w a b η.re η.im K L N x) :
    Γ ⊢[PRAAx] test a b η (entry (rowMajor f w) (rowMajor g w) t (pairT N x)) K := by
  have ij := rowMajor_index L N t ht
  have hj := ij.andE₁
  have row : Γ ⊢[PRAAx] le one (principalBit f g a b η K N (inst2 w (quo t N) x)) := by
    ipra_elim h at (quo t N) with [hj] using [eachRow,subst_principalBit,subst_inst2,liftQ,liftZ_eq,ZT.subst]
  exact (test_congr _ _ _ _ _ _ hk (.andI (rowMajor_read f w N x t) (rowMajor_read g w N x t))).iffMpr
    (principal_at f g a b η _ _ _ _ hk ij.andE₂.andE₁ row)

theorem rowMajor_iff (f g : ZB) (w : PTm 2) (a b : ZT n) (η : QT n) (K L N x : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (le one (principalBit (rowMajor f w) (rowMajor g w) a b η K (L*N) (pairT N x)))
      (Fm.all (lt (var 0) (Syn.shift L) ⟶ le one (principalBit f g (liftZ a) (liftZ b) (liftQ η)
        (Syn.shift K) (Syn.shift N) (inst2 w (var 0) (Syn.shift x))))) := by
  refine .iffI ?_ ?_
  · ipra_enter_only [h] with [hk]
    have r := shifted_bit _ _ _ _ _ _ _ _ h
    simp only [Syn.shift,PTm.subst_mul,subst_pairT] at r
    exact .allImpI (row_of_major f g w _ _ _ _ _ _ _ _ (Order.shift_one_le hk).wk Prf.hyp0 r.wk)
  · ipra_enter_only [h] with [hk]
    change _ ⊢[PRAAx] eachRow f g w a b η.re η.im K L N x at h
    refine (column_test _ _ a b η _ _ _ hk).iffMpr (.allImpI ?_)
    have h' := h.shift
    have p := (Order.shift_one_le hk).wk (ψ := lt (var 0) (Syn.shift (L*N)))
    simp only [Fm.shift,Syn.shift,subst_eachRow,PTm.subst_mul,subst_pairT] at h' p ⊢
    exact major_entry f g w _ _ _ _ _ _ _ _ p Prf.hyp0 h'.wk

#print axioms row_of_major
#print axioms subst_eachRow
#print axioms major_entry
#print axioms rowMajor_iff

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

import IPRADerivations.Algebra.QuadraticIntegerColumn
import IPRADerivations.Algebra.QuadraticMatrixAssoc
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicAdjoint
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBasisRecovery

/-! # Columns of a cyclotomic multiplication block and its adjoint

Column l of multiplication by a polynomial is the action of Z^l on
its coefficient vector. For the adjoint, conjugate the coefficients
and apply the inverse-power matrix before the same action. -/

set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ scale subst_args)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramTable (cyclotomicRow)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
open CyclotomicPowerMatrix (powerMatrix power_matrix_at inversePowers inverse_powers_at)
open GaussianSignedAction (row)
open QuadraticMonicBlocks (block)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem block_power (A : QBody) (a b : ZT n) (P h l s y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] lt h (phi P))
    (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm (block A (cyclotomicRow P) (phi P) h l (pairT s y))
      (product powerMatrix A.transpose a b (phi P) h s (pairT l P) y) := by
  let x := powerAction P l
  have d (f : ZB) := ZT.eq_trans (column_dot f P h l (pairT s y) hp hh hl)
    (ZT.eq_symm (ZB.action_at row f (phi P) x (pairT s y) h))
  refine qt_symm (qt_trans (product_congr powerMatrix (integerMatrix row) A.transpose
    (column A.re A.im) a b (phi P) h h s s (pairT l P) x y (pairT s y) ?_ ?_)
    (qt_trans (integer_column row A.re A.im a b (phi P) h s x (pairT s y)) (qt_symm (.andI (d A.re) (d A.im)))))
  · ipra_enter [hk] with [hh,hl] using [x,subst_pairT,subst_powerAction,phi]
    ipra_scope k sh Δ shifting [P,h,l]
    refine qt_trans (power_matrix_at P' l' h' k) ?_
    simp only [integerMatrix,cell,val,ZB.val_zero]
    have v := power_row P' h' k l' hh hk hl
    ipra_rw [add_comm k l'] at v using [ZT.subst_eq,CyclotomicPowerMatrix.subst_coefficient,
      ZB.subst_val,subst_pairT,subst_powerAction]
    exact .andI (ZT.eq_symm v) (ZT.eq_refl _)
  · refine .allImpI ?_
    rw [shift_pairT]
    ipra_scope k sh Δ
    exact qt_trans (A.transpose_at (sh s) k (sh y))
      (qt_symm (column_at A.re A.im k (sh s) (pairT (sh s) (sh y))))

private theorem scaled_term (A B : QBody) (a b r : ZT n) (u : QT n) (h s x y k : PTm n)
    (e : Γ ⊢[PRAAx] QT.eqFm (A.cell h k x) ⟨r,ZT.ofNat zero⟩)
    (d : Γ ⊢[PRAAx] QT.eqFm (B.cell k s y) u) :
    Γ ⊢[PRAAx] QT.eqFm ((terms A B).val k (termArgs a b h s x y)) (scale r u) := by
  refine qt_trans (terms_at A B a b h s x y k) (.andI ?_ ?_) <;> apply ZT.derive <;>
    simp only [QT.mul,scale,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_eq e.andE₁,ZT.toZ_eq e.andE₂,
      ZT.toZ_eq d.andE₁,ZT.toZ_eq d.andE₂] <;> simp [ZT.toZ_ofNat]

private theorem conjugate_scale (b r : ZT n) {u v : QT n}
    (e : Γ ⊢[PRAAx] QT.eqFm u (scale r v)) :
    Γ ⊢[PRAAx] QT.eqFm (QT.conj b u) (scale r (QT.conj b v)) := by
  refine .andI ?_ ?_
  · ipra_zlc [QT.conj,scale] e.andE₁ + ZT.toZ Γ b * e.andE₂
  · ipra_zlc [QT.conj,scale] -e.andE₂

theorem conjugate_block_power (A : QBody) (a b : ZT n) (P h l s y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] lt h (phi P))
    (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm (QT.conj b (block A (cyclotomicRow P) (phi P) h l (pairT s y)))
      (product powerMatrix (conjugateTranspose A) a b (phi P) h s (pairT l P) (conjArgs b y)) := by
  have e := block_power A a b P h l s y hp hh hl
  refine qt_trans (v := QT.conj b (product powerMatrix A.transpose a b (phi P) h s (pairT l P) y))
    ?_ (sum_conj (terms powerMatrix A.transpose) (terms powerMatrix (conjugateTranspose A)) b
      (phi P) (termArgs a b h s (pairT l P) y) (termArgs a b h s (pairT l P) (conjArgs b y))
      (.allImpI ?_))
  · apply QT.derive a b
    rw [QT.toQ_conj,QT.toQ_conj,QT.toQ_eq _ _ e]
  simp only [Syn.shift,termArgs,conjArgs,subst_args,subst_pairT]
  ipra_scope k sh Δ shifting [P,h,l,s,y]
  have m := power_matrix_at (Γ := Δ) P' l' h' k
  exact qt_trans (conjugate_scale (liftZ b) _ (scaled_term powerMatrix A.transpose (liftZ a)
    (liftZ b) _ (A.cell s' k y') h' s' (pairT l' P') y' k m (A.transpose_at s' k y')))
    (qt_symm (scaled_term powerMatrix (conjugateTranspose A) (liftZ a) (liftZ b)
      _ _ h' s' (pairT l' P') (conjArgs (liftZ b) y') k m
      (conjugate_transpose_at A (liftZ b) s' k y')))

theorem adjoint_power (A : QBody) (order size : PTm 2) (a : ZT n) (P U x p i j h : PTm n)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] QT.eqFm ((adjoint A order size).cell (i*U+j) h (pairT p x))
      (product inversePowers (conjugateTranspose A) a (ZT.ofNat one) (phi P) h (j*U+i)
        P (conjArgs (ZT.ofNat one) (pairT p x))) := by
  refine qt_trans (adjoint_at A order size P U x p i j h ho hu hj)
    (sum_congr (adjointTerms A) (terms inversePowers (conjugateTranspose A)) (phi P)
      (adjointArgs P h (j*U+i) (pairT p x)) (termArgs a (ZT.ofNat one) h (j*U+i)
        P (conjArgs (ZT.ofNat one) (pairT p x))) (.allImpI ?_))
  simp only [Syn.shift,subst_adjointArgs,termArgs,conjArgs,subst_args,subst_pairT,
    ZT.subst,ZT.ofNat,PTm.subst_zero,one,PTm.subst_succ]
  ipra_scope k sh Δ
  exact qt_trans (adjoint_term A (sh P) (sh h) (sh (j*U+i)) (pairT (sh p) (sh x)) k)
    (qt_symm (scaled_term inversePowers (conjugateTranspose A) (liftZ a) (ZT.ofNat one)
      _ _ (sh h) (sh (j*U+i)) (sh P) (conjArgs (ZT.ofNat one) (pairT (sh p) (sh x))) k
      (inverse_powers_at (sh P) (sh h) k)
      (conjugate_transpose_at A (ZT.ofNat one) (sh (j*U+i)) k (pairT (sh p) (sh x)))))

theorem adjoint_block_power (A : QBody) (order size : PTm 2) (a : ZT n)
    (P U x p i j h l : PTm n)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hp : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] lt j U)
    (hh : Γ ⊢[PRAAx] lt h (phi P)) (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm
      (block (adjoint A order size) (cyclotomicRow P) (phi P) h l (pairT (i*U+j) (pairT p x)))
      (product (powerMatrix.mul inversePowers) (conjugateTranspose A) a (ZT.ofNat one)
        (phi P) h (j*U+i) (mulArgs a (ZT.ofNat one) (phi P) (pairT l P) P)
        (conjArgs (ZT.ofNat one) (pairT p x))) := by
  let b := ZT.ofNat (one : PTm n)
  refine qt_trans (block_power (adjoint A order size) a b P h l (i*U+j) (pairT p x) hp hh hl)
    (qt_trans ?_ (product_assoc powerMatrix inversePowers (conjugateTranspose A) a b
      (phi P) (phi P) h (j*U+i) (pairT l P) P (conjArgs b (pairT p x))))
  refine product_right powerMatrix (adjoint A order size).transpose
    (inversePowers.mul (conjugateTranspose A)) a b (phi P) h (i*U+j) (j*U+i) (pairT l P) (pairT p x)
    (mulArgs a b (phi P) P (conjArgs b (pairT p x))) ?_
  ipra_enter [_hk] with [ho,hu,hj] using [b,mulArgs,conjArgs,subst_args,subst_pairT,subst_inst2,phi,
    ZT.subst_ofNat,one]
  ipra_scope k sh Δ shifting [P,U,x,p,i,j]
  exact qt_trans ((adjoint A order size).transpose_at (i'*U'+j') k (pairT p' x'))
    (qt_trans (adjoint_power A order size (liftZ a) P' U' x' p' i' j' k ho hu hj)
      (qt_symm (mul_at inversePowers (conjugateTranspose A) (liftZ a) (ZT.ofNat one)
        (phi P') k (j'*U'+i') P' (conjArgs (ZT.ofNat one) (pairT p' x')))))

#print axioms block_power
#print axioms conjugate_block_power
#print axioms adjoint_power
#print axioms adjoint_block_power

end LeanProofs.IPRA.Analysis.CyclotomicFrame

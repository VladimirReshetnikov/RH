import IPRADerivations.Algebra.QuadraticConjugateTranspose
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicInversePower

/-! # Adjoint of a matrix with cyclotomic coefficients

For the (i,j) entry, take the (j,i) polynomial, send β to 1 − β
in its coefficients and replace each power Z^k by Z^(P−k).
The scalar matrix has zero imaginary part, so the product uses
only the additive structure of the quadratic order. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale subst_args)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
  (conjugateTranspose conjugate_transpose_at conjArgs qt_trans terms terms_at termArgs)
open CyclotomicPowerMatrix (inversePowers inverse_powers_at coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def adjointTerms (A : QBody) := terms inversePowers (conjugateTranspose A)

def adjointArgs (P h s y : PTm n) :=
  termArgs (ZT.ofNat zero) (ZT.ofNat one) h s P (conjArgs (ZT.ofNat one) y)

ipra_subst adjointArgs [termArgs,conjArgs,subst_args,subst_pairT,ZT.ofNat,ZT.subst,one]

theorem adjoint_term (A : QBody) (P h s y k : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((adjointTerms A).val k (adjointArgs P h s y))
      (scale (coefficient P h (monus P k)) (QT.conj (ZT.ofNat one) (A.cell s k y))) := by
  have d := inverse_powers_at (Γ := Γ) P h k
  have u := conjugate_transpose_at (Γ := Γ) A (ZT.ofNat one) s k y
  refine qt_trans (terms_at inversePowers (conjugateTranspose A) (ZT.ofNat zero) (ZT.ofNat one)
    h s P (conjArgs (ZT.ofNat one) y) k) ?_
  refine .andI ?_ ?_ <;> apply ZT.derive <;>
    simp only [QT.mul,scale,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq d.andE₁,ZT.toZ_eq d.andE₂,
      ZT.toZ_eq u.andE₁,ZT.toZ_eq u.andE₂] <;> simp [ZT.toZ_ofNat]

private def adjointBody (A : QBody) (order size : PTm 2) : QT 4 :=
  let P := inst2 order zero (var 3)
  let U := inst2 size zero (var 3)
  let s := rem (var 1) U * U + quo (var 1) U
  (adjointTerms A).sum (phi P) (adjointArgs P (var 0) s (pairT (var 2) (var 3)))

def adjoint (A : QBody) (order size : PTm 2) := QBody.bundle (adjointBody A order size)

theorem adjoint_read (A : QBody) (order size : PTm 2) (P U x p s h : PTm n)
    (hp : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) :
    Γ ⊢[PRAAx] QT.eqFm ((adjoint A order size).cell s h (pairT p x))
      ((adjointTerms A).sum (phi P) (adjointArgs P h (rem s U*U+quo s U) (pairT p x))) := by
  have t := QBody.bundle_at (Γ := Γ) (adjointBody A order size) h ![s,p,x]
  simp only [adjointBody,QBody.sum,ZB.subst_sum,subst_adjointArgs,subst_pairT,phi,rem,quo,
    subst_ap2,PTm.subst_mul,PTm.subst_add,subst_inst2,PTm.subst_zero,Syn.subst_var] at t
  refine qt_trans t (.andI ?_ ?_) <;> simp only [QBody.sum] <;>
    ipra_rw [hp,hu] using [ZT.subst_eq,ZB.subst_sum,subst_adjointArgs,subst_pairT,subst_ap2] <;>
    exact ZT.eq_refl _

theorem adjoint_at (A : QBody) (order size : PTm 2) (P U x p i j h : PTm n)
    (hp : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] QT.eqFm ((adjoint A order size).cell (i*U+j) h (pairT p x))
      ((adjointTerms A).sum (phi P) (adjointArgs P h (j*U+i) (pairT p x))) := by
  have d := div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj))
    (congrAdd (mul_comm i U) (.eqRefl j)) hj
  refine qt_trans (adjoint_read A order size P U x p _ _ hp hu) (.andI ?_ ?_) <;>
    simp only [QBody.sum] <;>
    ipra_rw [d.andE₂,d.andE₁] using [ZT.subst_eq,ZB.subst_sum,subst_adjointArgs] <;>
    exact ZT.eq_refl _

#print axioms adjoint_term
#print axioms adjoint_read
#print axioms adjoint_at

end LeanProofs.IPRA.Analysis.CyclotomicFrame

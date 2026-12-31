import IPRADerivations.Algebra.QuadraticIntegerColumn
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPowerMatrix
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ReductionRead
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceKernelNumerator

/-! # Adjoint of a cyclotomic power for the trace pairing

The trace pairing of a basis vector with a reduced power only depends
on the difference of their exponents modulo the conductor. Moving a
power across the pairing therefore replaces it by its inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)
open LeanProofs.IPRA.AnalyticNumberTheory
open GRH.SpreadNeighborTraceReduction (powers address subst_address numerator_at)
open GRH.SpreadNeighborCyclotomic (traceProduct subst_traceProduct gap_product
  exchanged_product read_scan)
open GRH.TerminalVacuumCyclotomicEvaluation (coeffBody coefficient_at)
open Ramanujan (traceKernel traceKernel_symm numerator_dot)
open Totient (phi phi_le_self)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianPolynomialMultiplicationMatrix (slot_pred)
open GaussianSignedAction (code)
open GaussianSignedScalar (signed_congr signed_balance)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.QBody

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Pair row i with the reduction of Z^(k+j), without restricting the exponent. -/
theorem trace_power_dot (P k i j : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hi : Γ ⊢[PRAAx] lt i (phi P)) :
    Γ ⊢[PRAAx] traceProduct P i (k+j) ≐ code
      (ZB.dot traceKernel powerMatrix.transpose.re (phi P) (pairT i P) (pairT j (pairT k P))) := by
  have h := lt_of_lt_of_le hi (phi_le_self P)
  refine (numerator_at (k+j) hp (le_of_lt h)).eqSymm.eqTrans
    (numerator_dot coeffBody powerMatrix.transpose.re P i (phi P) _ _ hp h ?_)
  unfold Ramanujan.readsColumn
  ipra_enter [hr] with [hp] using [subst_address,subst_pairT,phi]
  ipra_scope r sh Δ shifting [P,k,j]
  have e := qt_trans (powerMatrix.transpose_at (Γ := Δ) r j' (pairT k' P'))
    (power_matrix_at P' k' r j')
  exact (coefficient_at (powers P' (k'+j')) (pred (phi P')) r).eqTrans
    ((entry_congr (.eqRefl _) (slot_pred _ _ (AnalyticNumberTheory.Order.phi_positive hp)).eqSymm).eqTrans
      ((coefficient_code _ _ _ hp hr).eqTrans (signed_congr (ZT.eq_symm e.andE₁))))

private theorem scalar_product (a b r : ZT n) {u v : QT n}
    (e : Γ ⊢[PRAAx] QT.eqFm v u) (t : Γ ⊢[PRAAx] ZT.eq u.im (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] QT.eqFm (QT.mul a b ⟨r,ZT.ofNat zero⟩ u) ⟨r*v.re,ZT.ofNat zero⟩ := by
  refine .andI ?_ ?_
  · ipra_zlc [QT.mul] -ZT.toZ Γ r * e.andE₁
  · ipra_zlc [QT.mul] ZT.toZ Γ r * t

theorem trace_power_product (a b : ZT n) (P k i j : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (product (integerMatrix traceKernel) powerMatrix a b (phi P)
      i j P (pairT k P))
      ⟨ZB.dot traceKernel powerMatrix.transpose.re (phi P) (pairT i P) (pairT j (pairT k P)),
        ZT.ofNat zero⟩ := by
  let D := integerMatrix (ZB.dotBody traceKernel powerMatrix.transpose.re)
  refine qt_trans (sum_congr (terms (integerMatrix traceKernel) powerMatrix) D (phi P)
    (termArgs a b i j P (pairT k P)) (pairT (pairT i P) (pairT j (pairT k P))) (.allImpI ?_))
    (.andI (ZT.eq_refl _) (ZT.derive (by simp [D,integerMatrix,sum,ZB.toZ_sum_zeroB])))
  simp only [Syn.shift,termArgs,subst_args,subst_pairT]
  ipra_scope r sh Δ shifting [P,i,j,k]
  have e := powerMatrix.transpose_at (Γ := Δ) r j' (pairT k' P')
  have t := power_matrix_at (Γ := Δ) P' k' r j'
  refine qt_trans (terms_at _ _ (liftZ a) (liftZ b) _ _ _ _ r) ?_
  simp only [D,integerMatrix,cell,val,ZB.val_zero]
  exact qt_trans (scalar_product (liftZ a) (liftZ b) (traceKernel.val r (pairT i' P')) e t.andE₂)
    (.andI (ZT.eq_symm (ZB.dot_at _ _ _ _ _)) (ZT.eq_refl _))

private theorem translated (P i j d : PTm n) :
    Γ ⊢[PRAAx] traceProduct P (i+d) (j+d) ≐ traceProduct P i j := by
  refine (gap_product _ _ _).eqTrans (Prf.eqTrans ?_ (gap_product _ _ _).eqSymm)
  ipra_rw [monus_add_add i j d,monus_add_add j i d] using [subst_traceProduct]

theorem trace_power_shift (P k i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le k P) :
    Γ ⊢[PRAAx] traceProduct P j (k+i) ≐ traceProduct P i (monus P k+j) := by
  let d := monus P k
  have h : Γ ⊢[PRAAx] (k+i)+d ≐ i+P*one := by ipra_lc -natEq (eq_add_of_le hk)
  refine (exchanged_product _ _ _).eqTrans ((translated P (k+i) j d).eqSymm.eqTrans
    ((read_scan _ _ hp).eqSymm.eqTrans ?_))
  ipra_rw [h,Division.rem_add_mul,add_comm j d] using [subst_cell]
  exact read_scan _ _ hp

theorem trace_power_reciprocal (a b : ZT n) (P k i j : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hi : Γ ⊢[PRAAx] lt i (phi P)) (hj : Γ ⊢[PRAAx] lt j (phi P))
    (hk : Γ ⊢[PRAAx] le k P) :
    Γ ⊢[PRAAx] QT.eqFm
      (product (integerMatrix traceKernel) powerMatrix a b (phi P) j i P (pairT k P))
      (product (integerMatrix traceKernel) powerMatrix a b (phi P) i j P (pairT (monus P k) P)) := by
  refine qt_trans (trace_power_product a b P k j i)
    (qt_trans ?_ (qt_symm (trace_power_product a b P (monus P k) i j)))
  exact .andI (signed_balance ((trace_power_dot P k j i hp hj).eqSymm.eqTrans
    ((trace_power_shift P k i j hp hk).eqTrans (trace_power_dot P (monus P k) i j hp hi))))
    (ZT.eq_refl _)

theorem power_adjoint (a b : ZT n) (P k i j : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hi : Γ ⊢[PRAAx] lt i (phi P)) (hj : Γ ⊢[PRAAx] lt j (phi P))
    (hk : Γ ⊢[PRAAx] le k P) :
    Γ ⊢[PRAAx] QT.eqFm
      (product powerMatrix.transpose (integerMatrix traceKernel) a b (phi P) i j (pairT k P) P)
      (product (integerMatrix traceKernel) powerMatrix a b (phi P) i j P (pairT (monus P k) P)) := by
  let R := integerMatrix traceKernel
  refine qt_trans (product_right powerMatrix.transpose R R.transpose a b (phi P)
    i j j (pairT k P) P P ?_) (qt_trans (qt_symm (product_flip R powerMatrix a b
      (phi P) j i P (pairT k P))) ?_)
  · ipra_enter [_ht] with [hp]
    ipra_scope t sh Δ
    refine qt_symm (qt_trans (R.transpose_at (sh j) t (sh P)) ?_)
    simp only [R,integerMatrix,cell,val,ZB.val_zero]
    exact .andI (traceKernel_symm _ _ _ hp) (ZT.eq_refl _)
  exact trace_power_reciprocal a b P k i j hp hi hj hk

#print axioms trace_power_dot
#print axioms trace_power_product
#print axioms trace_power_shift
#print axioms trace_power_reciprocal
#print axioms power_adjoint

end LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix

import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicPower

/-! # Multiplication and conjugation tables for Xʰ + 1 -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat colOfMat_at stdCol matMul_stdCol)
open private lt_one_eq_zero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j h : PTm n}

private def shiftBody : PTm 3 :=
  cell (power (fstT (var 2)) (sndT (var 2) + var 1)) (var 0) zero

def shiftMatrix (h t : PTm n) :=
  table shiftBody h h (pairT h t)

def basis (h : PTm n) :=
  sequence (shiftMatrix (var 1) (var 0)) h h

def inverseIndex (h j : PTm n) := monus (h+h) j

private def reflectBody : PTm 3 :=
  cell (power (var 2) (inverseIndex (var 2) (var 1))) (var 0) zero

def conjugation (h : PTm n) := table reflectBody h h h

ipra_subst shiftMatrix [subst_table,subst_pairT]
ipra_subst basis [subst_sequence]
ipra_subst inverseIndex []
ipra_subst conjugation [subst_table]

theorem basis_at (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] entry (basis h) i ≐ shiftMatrix h i := by
  refine (sequence_decode _ hi).eqTrans ?_
  simp only [inst2,subst_shiftMatrix,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

theorem shift_at (t : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (shiftMatrix h t) i j ≐ cell (power h (t+j)) i zero := by
  have value := table_lookup shiftBody h h (pairT h t) i j hi hj
  simp only [shiftBody,subst_cell,subst_power,subst_fstT,subst_sndT,PTm.subst_add,PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.tail_cons] at value
  refine value.eqTrans ?_
  ipra_rw [fst_pair h t,snd_pair h t] using [subst_cell,subst_power]

theorem reflect_at (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (conjugation h) i j ≐ cell (power h (inverseIndex h j)) i zero := by
  have value := table_lookup reflectBody h h h i j hi hj
  simp only [reflectBody,subst_cell,subst_power,subst_inverseIndex,PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.tail_cons] at value
  exact value

theorem shift_col (t : PTm n) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (colOfMat (shiftMatrix h t) j h) (power h (t+j)) h one := by
  unfold matEq matEqRow
  ipra_enter [hi,hz] with [hj] using [subst_cell,subst_rationalEq,subst_colOfMat,
    subst_shiftMatrix,subst_power]
  ipra_rw [lt_one_eq_zero hz] using [subst_rationalEq,subst_cell]
  exact rationalEq_of_eq ((colOfMat_at _ _ _ _ hi).eqTrans (shift_at _ hi hj))

theorem reflect_col (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (colOfMat (conjugation h) j h) (power h (inverseIndex h j)) h one := by
  unfold matEq matEqRow
  ipra_enter [hi,hz] with [hj] using [subst_cell,subst_rationalEq,subst_colOfMat,
    subst_conjugation,subst_power,subst_inverseIndex]
  ipra_rw [lt_one_eq_zero hz] using [subst_rationalEq,subst_cell]
  exact rationalEq_of_eq ((colOfMat_at _ _ _ _ hi).eqTrans (reflect_at hi hj))

#print axioms basis_at
#print axioms shift_col
#print axioms reflect_col

end LeanProofs.IPRA.Analysis.RationalNegacyclic

import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic
import IPRADerivations.Foundations.SequenceLookupTactic

/-! # Rational structure constants from a program for basis products

For each left basis index `i`, store the matrix whose column `k` is the
program's output on `i, k, x`. Reading the product of two basis vectors
uses no associativity or unit hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalStructureTable

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell)
open RationalDivision (rationalEq_of_eq)
open RationalArgmin (subst_rationalEq)
open RationalMatrixAlgebra (cell_congr matEq matEqRow matEq_trans)
open RationalStarAlgebraTraceForm (algMul stdCol regRep_stdCol matMul_stdCol colOfMat
  subst_colOfMat colOfMat_at colOfMat_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d i k r : PTm n}

private def coefficientBody (T : PTm 3) : PTm 3 :=
  cell (inst3 T (fstT (var 2)) (var 1) (sndT (var 2))) (var 0) zero

private def matrixBody (T : PTm 3) : PTm 2 :=
  Foundations.Table.table (coefficientBody T) (fstT (var 1)) (fstT (var 1))
    (pairT (var 0) (sndT (var 1)))

/-- The sequence of left multiplication matrices for the prescribed basis products. -/
def table (T : PTm 3) (d x : PTm n) := sequence (matrixBody T) d (pairT d x)

ipra_subst table [subst_sequence, subst_pairT]

theorem table_at (T : PTm 3) (x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hk : Γ ⊢[PRAAx] lt k d) (hr : Γ ⊢[PRAAx] lt r d) :
    Γ ⊢[PRAAx] cell (entry (table T d x) i) r k ≐ cell (inst3 T i k x) r zero := by
  have matrix : Γ ⊢[PRAAx] entry (table T d x) i ≐
      Foundations.Table.table (coefficientBody T) d d (pairT i x) := by
    ipra_seq hi [matrixBody, Foundations.Table.subst_table]
  refine (cell_congr matrix (.eqRefl r) (.eqRefl k)).eqTrans ?_
  ipra_table hr hk [coefficientBody, subst_cell, subst_inst3]

theorem column (T : PTm 3) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] matEq (colOfMat (entry (table T d x) i) k d) (inst3 T i k x) d one := by
  unfold matEq matEqRow
  ipra_enter [hr, hz] with [hi, hk] using [subst_cell, subst_rationalEq, subst_colOfMat,
    subst_entry, subst_table, subst_inst3]
  ipra_rw [Order.eq_zero_of_lt_one hz] using [subst_rationalEq, subst_cell]
  exact rationalEq_of_eq ((colOfMat_at _ _ _ _ hr).eqTrans (table_at T _ hi hk hr))

/-- Multiplying standard columns recovers the specified product column. -/
theorem algMul_stdCol (T : PTm 3) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] matEq (algMul (table T d x) d (stdCol d i) (stdCol d k)) (inst3 T i k x) d one := by
  unfold algMul
  refine matEq_trans (matMul_stdCol _ _ _ _ hk) ?_
  exact matEq_trans (colOfMat_congr_matEq (regRep_stdCol (table T d x) d i hi) hk)
    (column T x hi hk)

#print axioms subst_table
#print axioms table_at
#print axioms column
#print axioms algMul_stdCol

end LeanProofs.IPRA.Analysis.RationalStructureTable

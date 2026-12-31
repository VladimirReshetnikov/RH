import IPRADerivations.Analysis.LinearAlgebra.Local.RationalChartCorrection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndividualRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiDualTable

/-! # The square table of normalized unit rows

Select the first f unit labels of a split table with f columns.
The dual columns give a right inverse modulo p. Correcting this
inverse over the rationals gives an integral inverse on both sides. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open Fermat (subst_prime)
open Totient (phi)
open ReducedResidues (label subst_label labels subst_labels labels_valid label_unit below)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalInnerInverse (nextRow_entry)
open RationalIntegralBlocks (integerRect)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalMatrixAlgebra
open RationalMatrixValuation (correctedInverse subst_correctedInverse corrected_inverse)
open RationalRowLookup (selection subst_selection selected_at valid_at subst_columns
  columns_integral dual_modAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h M T X f H i : PTm n}

def squareLookup (M f H : PTm n) := matMul (selection (labels M) f M) H f M f

def lookupInverse (p h M T X f H : PTm n) :=
  correctedInverse p (squareLookup M f H)
    (RationalRowLookup.columns dualBody (labels M) f f (dualData p h T X f)) f f

ipra_subst squareLookup [subst_matMul,subst_selection,subst_labels]
ipra_subst lookupInverse [subst_correctedInverse,subst_squareLookup,subst_columns,subst_labels,
  subst_dualData]

theorem square_lookup_row (H : PTm n) (size : Γ ⊢[PRAAx] le f (phi M))
    (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] matEq (nextRow (squareLookup M f H) i f) (nextRow H (label M i) f) one f := by
  unfold matEq matEqRow
  ipra_enter [hz,hj] with [size,hi] using [phi,subst_ap2,subst_rationalEq,subst_cell,
    subst_nextRow,subst_squareLookup,subst_label]
  ipra_scope [_,_] _ _ shifting [H,M,f,i]
  ipra_rw [Order.eq_zero_of_lt_one hz] using [subst_rationalEq,subst_cell]
  ipra_rw [nextRow_entry (squareLookup M' f' H') i' hj,
    nextRow_entry H' (label M' i') hj] using [subst_rationalEq]
  exact selected_at H' hi (valid_at (labels_valid size) hi) hj

theorem square_lookup_integral (hp : Γ ⊢[PRAAx] prime p) (size : Γ ⊢[PRAAx] le f (phi M))
    (rows : Γ ⊢[PRAAx] splitRows p h M T f H) :
    Γ ⊢[PRAAx] integralRect p (squareLookup M f H) f f := by
  have wf := wellFormedRect_matMul (Γ := Γ) (selection (labels M) f M) H f M f
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp,size,rows,wf] using [subst_prime,phi,subst_ap2,subst_splitRows,
    subst_wellFormedRect,subst_matMul,subst_selection,subst_labels,subst_squareLookup,
    subst_integral,subst_cell]
  ipra_scope [_,_] _ _ shifting [H]
  have small := lt_of_lt_of_le hi size
  have row := ((split_at rows (below _ _ small)).andE₁.impE (label_unit small)).andE₁
  exact integral_of_rationalEq hp (wellFormedRect_at wf hi hj)
    (selected_at H' hi (valid_at (labels_valid size) hi) hj)
    (integral_congr (.eqRefl _) (nextRow_entry _ _ hj) (integralRect_at row (zero_lt_succ zero) hj))

theorem square_lookup_unimodular (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred p ≐ h*M) (size : Γ ⊢[PRAAx] le f (phi M))
    (ht : Γ ⊢[PRAAx] integerRect T f f) (hx : Γ ⊢[PRAAx] integralRect p X f one)
    (rows : Γ ⊢[PRAAx] splitRows p h M T f H) (norm : Γ ⊢[PRAAx] normalized p M H X f) :
    Γ ⊢[PRAAx] unimodular p (squareLookup M f H) (lookupInverse p h M T X f H) f := by
  have ip := columns_integral (dual_table_integral h M f hp ht hx)
  have red := dual_modAt hp (labels_valid size) (dual_table hp hh level size ht hx rows norm)
  ipra_obtain ⟨iz,hz,zh,_⟩ := corrected_inverse hp (le_refl one) ip red
  exact .andI (square_lookup_integral hp size rows) (.andI iz (.andI hz zh))

theorem square_lookup_inverse (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred p ≐ h*M) (size : Γ ⊢[PRAAx] le f (phi M))
    (ht : Γ ⊢[PRAAx] integerRect T f f) (hx : Γ ⊢[PRAAx] integralRect p X f one)
    (rows : Γ ⊢[PRAAx] splitRows p h M T f H) (norm : Γ ⊢[PRAAx] normalized p M H X f) :
    let R := lookupInverse p h M T X f H
    Γ ⊢[PRAAx] integralRect p R f f ⋏
      matEq (matMul R (squareLookup M f H) f f f) (identityMat f) f f := by
  have u := square_lookup_unimodular hp hh level size ht hx rows norm
  exact .andI u.andE₂.andE₁ u.andE₂.andE₂.andE₂

#print axioms subst_squareLookup
#print axioms subst_lookupInverse
#print axioms square_lookup_row
#print axioms square_lookup_integral
#print axioms square_lookup_unimodular
#print axioms square_lookup_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

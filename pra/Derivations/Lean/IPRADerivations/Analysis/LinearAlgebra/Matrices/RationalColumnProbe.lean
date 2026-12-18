import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectionMap

/-! # Test local integrality using right factors of any positive width

To read column j multiply by the matrix consisting of copies of the
j-th unit vector. The number of copies is independent of the width
of the matrix to be tested. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalColumnProbe

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open RationalArgmin (rationalEq)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalIndependentColumns (selectionMap selection_column selection_at subst_selectionMap)
open RationalMatrixAlgebra
open private product_column from IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedColumns

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W m k r i j l : PTm n}

def indices (r j : PTm n) := table (var 2) one r j
def probe (k r j : PTm n) := selectionMap (indices r j) k r

ipra_subst indices [subst_table]
ipra_subst probe [subst_selectionMap,subst_indices]

theorem index (j : PTm n) (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] cell (indices r j) zero l ≐ j :=
  table_lookup (var 2) one r j zero l (le_refl one) hl

theorem integral_probe (r : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] integralRect p (probe k r j) k r := by
  unfold integralRect integralRectRow probe
  ipra_enter [hi,hl] with [hp,hj] using
    [subst_prime,subst_selectionMap,subst_indices,subst_integral,subst_cell]
  ipra_scope [i,l] sh Δ shifting [k,r,j]
  ipra_rw [selection_at (indices r' j') k' r' i l hi hl,index j' hl] using [subst_integral,subst_cell]
  exact integralRect_at (integralRect_identityMat _ _ hp) hi hj

theorem sample (W : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul W (probe k r j) m k r) i l) (cell W i j) := by
  have col := selection_column (Γ := Γ) (indices r j) k r l hl
  ipra_rw [index j hl] at col using [subst_matEq,RationalOrthogonalBasis.subst_colVec]
  have mid := matEq_at (matMul_congr_right W m k one col) hi (show Γ ⊢[PRAAx] lt zero one from le_refl one)
  exact rationalEq_trans (product_column W (probe k r j) m k r i l hi hl)
    (rationalEq_trans mid (rationalEq_trans
      (rationalEq_symm (product_column W (identityMat k) m k k i j hi hj))
      (matEq_at (matMul_id_right W m k) hi hj)))

def probes (p W m k r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ integralRect (Syn.shift p)
    (matMul (Syn.shift W) (probe (Syn.shift k) (Syn.shift r) (var 0))
      (Syn.shift m) (Syn.shift k) (Syn.shift r)) (Syn.shift m) (Syn.shift r))

ipra_subst probes [subst_integralRect,subst_matMul,subst_probe,Syn.shift_subst,Syn.subst_shift]

theorem integral_of_probes (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] le one r)
    (hw : Γ ⊢[PRAAx] wellFormedRect W m k) (h : Γ ⊢[PRAAx] probes p W m k r) :
    Γ ⊢[PRAAx] integralRect p W m k := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp,hr,hw,h] using
    [subst_prime,subst_wellFormedRect,subst_probes,subst_integral,subst_cell]
  ipra_scope [i,j] sh Δ shifting [r]
  ipra_specialize h at j as val with [hj] using
    [probes,subst_integralRect,subst_matMul,subst_probe]
  exact integral_of_rationalEq hp (wellFormedRect_at hw hi hj)
    (rationalEq_symm (sample _ hi hj (l := zero) (r := r') hr)) (integralRect_at val hi (j := zero) hr)

#print axioms integral_probe
#print axioms sample
#print axioms integral_of_probes

end LeanProofs.IPRA.Analysis.RationalColumnProbe

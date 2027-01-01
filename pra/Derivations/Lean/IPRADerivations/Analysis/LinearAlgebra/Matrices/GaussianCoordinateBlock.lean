import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixEnergy
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalProductWitness
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalVariableBlocks
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianFiniteSumSquaredNorm
import IPRADerivations.Core.Chain
import IPRADerivations.Foundations.Table

/-! # Gaussian matrices from consecutive coordinates

Consume the coordinates column by column, in the same order as the
energy sum. The block may begin at any offset in a longer sequence. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.GaussianCoordinateBlock

open_ipra
open LeanProofs.IPRA.Foundations.Table (table table_lookup)
open GaussianFiniteSumSquaredNorm (normBody norm_term)
open GaussianMatrixEnergy (total columnBody column_at entry_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalMetric (qnormSq)
open GaussianRationalProductWitness (qnormSq_congr)
open RationalFiniteSum (sum)
open RationalKernel (sum_eq)
open RationalVariableBlocks (uniform)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T m k s x i j : PTm n} {f : PTm 2}

def column (f : PTm 2) (T m s x j : PTm n) := Fm.all
  (lt (var 0) (Syn.shift m) ⟶
    cell (Syn.shift T) (var 0) (Syn.shift j) ≐
      inst2 f (Syn.shift s + (Syn.shift j * Syn.shift m + var 0)) (Syn.shift x))

def reads (f : PTm 2) (T m k s x : PTm n) := Fm.all
  (lt (var 0) (Syn.shift k) ⟶
    column f (Syn.shift T) (Syn.shift m) (Syn.shift s) (Syn.shift x) (var 0))

ipra_subst column
ipra_subst reads

theorem read_at (h : Γ ⊢[PRAAx] reads f T m k s x)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell T i j ≐ inst2 f (s + (j*m+i)) x := by
  ipra_specialize h at j as c with [hj] using [reads,subst_column]
  ipra_elim c at i with [hi] using [column,subst_cell,subst_inst2]

private theorem norm_at (f : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (normBody f) i x ≐ qnormSq (inst2 f i x) := by
  rw [← norm_term]
  exact .eqRefl _

theorem energy (h : Γ ⊢[PRAAx] reads f T m k s x) :
    Γ ⊢[PRAAx] total T m k ≐ sum (offB (normBody f)) (k*m) (pairT s x) := by
  apply uniform
  ipra_enter [hj] with [h] using [subst_reads]
  refine (column_at _ _ _).eqTrans (sum_eq _ _ _ _ _ ?_)
  ipra_enter [hi] with [h,hj] using [subst_reads]
  exact ipra_chain [entry_at _ _ _,qnormSq_congr (read_at h hi hj),← norm_at _ _ _,
    ← offset_at _ _ _ _,← offset_at _ _ _ _]

private def body (f : PTm 2) : PTm 3 :=
  let m := fstT (var 2)
  let s := fstT (sndT (var 2))
  let x := sndT (sndT (var 2))
  inst2 f (s + (var 1 * m + var 0)) x

def matrix (f : PTm 2) (m k s x : PTm n) :=
  table (body f) m k (pairT m (pairT s x))

ipra_subst matrix

theorem matrix_at (f : PTm 2) (s x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (matrix f m k s x) i j ≐ inst2 f (s + (j*m+i)) x := by
  refine (table_lookup _ _ _ _ _ _ hi hj).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 (body f) i j (pairT m (pairT s x)) ≐ _
  ipra_eval! [body,subst_inst2]

theorem matrix_reads (f : PTm 2) (m k s x : PTm n) :
    Γ ⊢[PRAAx] reads f (matrix f m k s x) m k s x := by
  unfold reads column
  ipra_enter [hj,hi] using [subst_cell,subst_matrix,subst_inst2]
  exact matrix_at _ _ _ hi hj

theorem matrix_energy (f : PTm 2) (m k s x : PTm n) :
    Γ ⊢[PRAAx] total (matrix f m k s x) m k ≐ sum (offB (normBody f)) (k*m) (pairT s x) :=
  energy (matrix_reads f m k s x)

#print axioms subst_column
#print axioms subst_reads
#print axioms read_at
#print axioms energy
#print axioms subst_matrix
#print axioms matrix_at
#print axioms matrix_reads
#print axioms matrix_energy

end LeanProofs.IPRA.Analysis.GaussianCoordinateBlock

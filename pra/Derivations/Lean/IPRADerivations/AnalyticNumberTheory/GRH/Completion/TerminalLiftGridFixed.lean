import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFixedSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftGrid

/-! # A projection on the sum over class tuples

Read each final loop value as a column of a single table. Agreement
after applying the projection can be checked separately on each
tuple, including when the tuple range is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFixedColumns (fixed_sum)
open GaussianMatrixColumn (column product)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMatrixTrace (same subst_same)
open TerminalLiftTuple (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program) {x m p P : PTm n}

def finalTable (x m : PTm n) :=
  table s.finalCell (s.width x m) (count s.radix x m) (pairT x m)

def fixedValues (P x m : PTm n) :=
  let v := s.value (Syn.shift x) (var 0) (Syn.shift m)
  let b := Syn.shift (s.width x m)
  Fm.all (lt (var 0) (Syn.shift (count s.radix x m)) ⟶
    same (rightMap (Syn.shift P) v b b one) v b one)

ipra_subst finalTable [subst_table,subst_width,subst_count]
ipra_subst fixedValues [subst_same,subst_rightMap,subst_value,subst_width,subst_count]

theorem final_column (hp : Γ ⊢[PRAAx] lt p (count s.radix x m)) :
    Γ ⊢[PRAAx] column (s.finalTable x m) p (s.value x p m) (s.width x m) := by
  unfold column
  ipra_enter [hi] with [hp] using [subst_cell,subst_finalTable,subst_width,subst_value,subst_count]
  exact (table_lookup s.finalCell _ _ _ _ _ hi hp).eqTrans (s.final_at _ _ _ _)

theorem fixed_at (h : Γ ⊢[PRAAx] s.fixedValues P x m)
    (hp : Γ ⊢[PRAAx] lt p (count s.radix x m)) :
    let b := s.width x m
    let V := s.value x p m
    Γ ⊢[PRAAx] same (rightMap P V b b one) V b one := by
  ipra_elim h at p with [hp] using [fixedValues,subst_same,subst_rightMap,subst_width,subst_value]

theorem finalTable_fixed (h : Γ ⊢[PRAAx] s.fixedValues P x m) :
    let b := s.width x m
    let N := count s.radix x m
    Γ ⊢[PRAAx] same (rightMap P (s.finalTable x m) b b N) (s.finalTable x m) b N := by
  dsimp only [same,SpreadMatrixTrace.row]
  ipra_enter [hi,hp] with [h] using [subst_fixedValues,subst_rightMap,subst_finalTable,subst_width,subst_count]
  have col := s.final_column hp
  exact GaussianMatrixColumn.compare hi (product _ _ hp col) col (s.fixed_at h hp)

theorem sum_fixed (h : Γ ⊢[PRAAx] s.fixedValues P x m) :
    let b := s.width x m
    Γ ⊢[PRAAx] same (rightMap P (s.sum x m) b b one) (s.sum x m) b one := by
  refine fixed_sum (f := s.finalCell) (s.finalTable_fixed h) ?_
  ipra_enter [hi] using [subst_cell,subst_sum,subst_count,subst_width]
  exact s.sum_at _ _ _ hi

#print axioms subst_finalTable
#print axioms subst_fixedValues
#print axioms final_column
#print axioms fixed_at
#print axioms finalTable_fixed
#print axioms sum_fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

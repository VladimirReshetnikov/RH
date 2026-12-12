import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftIteration

/-! The response of the class sum is computed directly from the
last vectors of the ordered matrix loops. Read both its row norm
and the single-tuple energy on the same Gaussian grid. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFiniteSumSquaredNorm (normBody norm_term)
open GaussianGridSumSquaredNorm (squareGrid column_square)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalFubini (row column columnBody rowSumBody row_sum_at column_entry)
open GaussianRationalProductWitness (qnormSq_congr)
open RationalArgmin (rationalEq_congr)
open TerminalLiftTuple (count)
open TerminalLiftResidual (norm)
open private unit_norm_at from IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalGoodProjectionNorm

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)
local notation "w" => (one : PTm 2)
local notation "rsum" => RationalFiniteSum.sum

def finalCell : PTm 3 :=
  cell (s.value (fstT (var 2)) (var 1) (sndT (var 2))) (var 0) zero

def sumCell : PTm 3 := row s.finalCell (var 0)
  (count s.radix (fstT (var 2)) (sndT (var 2))) (var 2)

def sum (x m : PTm n) := table s.sumCell (s.width x m) one (pairT x m)

ipra_subst sum

theorem final_at (x m i p : PTm n) :
    Γ ⊢[PRAAx] inst3 s.finalCell i p (pairT x m) ≐ cell (s.value x p m) i zero := by
  ipra_eval [finalCell]

theorem sum_at (x m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (s.width x m)) :
    Γ ⊢[PRAAx] cell (s.sum x m) i zero ≐ row s.finalCell i (count s.radix x m) (pairT x m) := by
  refine (table_lookup s.sumCell _ _ _ _ _ hi (le_refl one)).eqTrans ?_
  ipra_eval [sumCell]

theorem column_energy (x m p : PTm n) :
    Γ ⊢[PRAAx] fstT (column (squareGrid s.finalCell) p (s.width x m) (pairT x m)) ≐
      norm (s.value x p m) (s.width x m) zero := by
  refine (column_square s.finalCell p (s.width x m) (pairT x m)).eqTrans ?_
  apply RationalFiniteSum.sum_ext
  ipra_enter [hi] using [norm_term]
  ipra_scope i sh Δ shifting [x,m,p]
  have left := qnormSq_congr ((column_entry (Γ := Δ) s.finalCell i p' (pairT x' m')).eqTrans
    (s.final_at x' m' i p'))
  rw [GaussianRationalFubini.column_body_at] at left
  exact rationalEq_congr left.eqSymm (unit_norm_at (s.value x' p' m') zero i).eqSymm (.eqRefl _)

theorem sum_energy (x m : PTm n) :
    Γ ⊢[PRAAx] rsum (normBody (rowSumBody s.finalCell)) (s.width x m)
      (pairT (count s.radix x m) (pairT x m)) ≐ norm (s.sum x m) (s.width x m) zero := by
  apply RationalFiniteSum.sum_ext
  ipra_enter [hi] using [norm_term]
  ipra_scope i sh Δ shifting [x,m]
  have left := qnormSq_congr
    ((row_sum_at (Γ := Δ) s.finalCell i (count s.radix x' m') (pairT x' m')).eqTrans
      (s.sum_at x' m' i hi).eqSymm)
  rw [GaussianRationalFubini.row_sum_body_at] at left
  exact rationalEq_congr left.eqSymm (unit_norm_at (s.sum x' m') zero i).eqSymm (.eqRefl _)

#print axioms column_energy
#print axioms sum_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

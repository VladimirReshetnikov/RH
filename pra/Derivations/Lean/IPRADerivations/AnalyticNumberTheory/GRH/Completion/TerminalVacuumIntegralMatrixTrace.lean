import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumGaussianIntegral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixTrace
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.BoundedInductTactic

/-! The exact matrix trace of an integral multiplication table is
integral in the native Gaussian embedding. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumIntegralMatrixTrace

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteSum (sum subst_sum sum_zero sum_succ)
open GaussianRationalMatrixTrace (trace)
open GaussianRationalHorner (qadd qzero)
open GaussianScalarTriangularDeterminant (diagonalBody diagonal_body_at)
open RationalDeterminantPrimeIntegral (integerMatrix integerRow subst_integerMatrix subst_integerRow)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open TerminalVacuumGaussianIntegral (integer subst_integer embedded integer_congr sum_integer zero_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integerSummands (f : PTm 2) (N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ integer (inst2 f (var 0) (Syn.shift x)))

ipra_subst integerSummands [subst_integer,Syn.subst_shift,Syn.shift_subst]

theorem summand_at (f : PTm 2) (N x i : PTm n) (h : Γ ⊢[PRAAx] integerSummands f N x)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] integer (inst2 f i x) := by
  ipra_elim h at i with [hi] using [integerSummands,subst_integer]

private def prefixInteger (f : PTm 2) (N x j : PTm n) : Fm PTm n := le j N ⟶ integer (sum f j x)

ipra_subst prefixInteger [subst_integer,subst_sum]

private theorem prefix_step (f : PTm 2) (N x j : PTm n)
    (h : Γ ⊢[PRAAx] integerSummands f N x) (ih : Γ ⊢[PRAAx] prefixInteger f N x j) :
    Γ ⊢[PRAAx] prefixInteger f N x (succ j) := by
  refine .impI ?_
  let Δ := le (succ j) N :: Γ
  have hj : Δ ⊢[PRAAx] le (succ j) N := Prf.hyp0
  have inside := lt_of_lt_of_le (Order.lt_succ_of_le (le_refl j)) hj
  have previous : Δ ⊢[PRAAx] integer (sum f j x) := ih.wk.impE (le_trans (le_succ_self j) hj)
  have step : Δ ⊢[PRAAx] sum f (succ j) x ≐ qadd (sum f j x) (inst2 f j x) :=
    GaussianRationalFiniteSum.sum_succ (Γ := Δ) f j x
  exact integer_congr step (sum_integer _ _ previous (summand_at f N x j h.wk inside))

/-- A finite Gaussian-rational sum of denominator-one codes is integral. -/
theorem sum_integral (f : PTm 2) (N x : PTm n) (h : Γ ⊢[PRAAx] integerSummands f N x) :
    Γ ⊢[PRAAx] integer (sum f N x) := by
  have all (j : PTm n) : Γ ⊢[PRAAx] prefixInteger f N x j := by
    ipra_binduct j
    · have eq : Γ ⊢[PRAAx] sum f zero x ≐ qzero := GaussianRationalFiniteSum.sum_zero f x
      exact .impI ((integer_congr eq zero_integral).wk)
    · ipra_step [ih] with [h] using [subst_prefixInteger,subst_integerSummands]
      ipra_scope j sh Δ
      exact prefix_step f (sh N) (sh x) j h ih
  exact (all N).impE (le_refl _)

private theorem cell_denominator (A m i j : PTm n) (h : Γ ⊢[PRAAx] integerMatrix A m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx] denominatorOf (cell A i j) ≐ one := by
  have row : Γ ⊢[PRAAx] integerRow A m i := by
    ipra_elim h at i with [hi] using [integerMatrix,subst_integerRow]
  ipra_elim row at j with [hj] using [integerRow,subst_cell,subst_denominatorOf,one]

/-- Every entry of the embedded integral matrix has integral real and
imaginary components, and its actual diagonal sum preserves that property. -/
theorem embedded_trace_integral (A m : PTm n) (h : Γ ⊢[PRAAx] integerMatrix A m) :
    Γ ⊢[PRAAx] integer (trace (matrix A m m) m) := by
  apply sum_integral
  unfold integerSummands
  ipra_enter [hi] with [h] using [subst_integer,subst_integerMatrix,subst_matrix]
  ipra_scope i sh Δ
  have den := cell_denominator (sh A) (sh m) i i h hi hi
  exact integer_congr (matrix_lookup (sh A) (sh m) (sh m) i i hi hi) (embedded _ den)

#print axioms embedded_trace_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumIntegralMatrixTrace

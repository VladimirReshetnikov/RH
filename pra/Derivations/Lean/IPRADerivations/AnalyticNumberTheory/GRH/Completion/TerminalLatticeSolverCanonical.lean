import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSolverRewind

/-! The actual rational solver returns well-formed entries. In
particular multiplying them by one does not change their codes. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSolver

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (guard_congr)
open RationalNormalForm (wellFormed subst_wellFormed)
open GaussianRationalHorner (qmul_canonical)
open GaussianRationalRowSpanRewind (backward rewind rewind_zero rewind_succ subst_rewind)
open GaussianRationalRowSpanPivotTransfer (transfer transfer_lookup)
open GaussianRationalFullReducedSpan (weights weights_lookup)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length coefficient_lookup)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open GaussianRationalPivotSearch (flag_cases)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMultiplicationMatrix (slot_range)
open RationalArithmetic (multiply multiply_guard)
open RationalGaussianEmbedding (embed embed_multiply embed_canonical embed_one scalarOne)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open TerminalLocalSolver (solve solve_at)
open TerminalInverseColumn (read read_at subst_read)
open TerminalCrossScalar (rows row_at subst_rows)
open TerminalWeightedLocal (subst_coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem solver (A B m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] wellFormed (cell (solve A B m) i j) := by
  refine guard_congr (solve_at _ _ _ _ _ hi hj) ?_
  unfold TerminalLocalSolver.column
  refine guard_congr (RationalRowSpanGaussianEmbedding.real_vector_lookup _ _ _ hi) ?_
  exact rewound _ _ _ _ _ hi (seed _ _ _ _ hi)

theorem original (A B m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] wellFormed (cell (rows (read (solve A B m) m) m) i zero) :=
  guard_congr (read_at _ _ _ hi) (solver _ _ _ _ _ (slot_range _ _ hi) (le_trans (Common.one_le_succ i) hi))

theorem unchanged (x : PTm n) (h : Γ ⊢[PRAAx] wellFormed x) :
    Γ ⊢[PRAAx] multiply scalarOne x ≐ x :=
  canonical_equal_of_embedding _ _ (multiply_guard _ _) h ((embed_multiply _ _).eqTrans
    ((GaussianRationalSyntheticDivision.qmul_congr embed_one (.eqRefl _)).eqTrans
      (GaussianPolynomialDeterminantTerms.one_mul_canonical _ (embed_canonical _))))

#print axioms solver
#print axioms original
#print axioms unchanged

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSolver

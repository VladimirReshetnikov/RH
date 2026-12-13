import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSolverCanonical

/-! Feed the finite trace recurrence into the original companion
row guard, with exactly the coefficients of the generator program. -/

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
open Primes (prime)
open TerminalTraceRecovery (modulus hankel nonsingular)
open TerminalLatticeDescent (loss)
open TerminalLatticeChart (recurs generator_integral modulus_of_traces)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_rows (p A B m : PTm n)
    (h : Γ ⊢[PRAAx] TerminalWeightedLocal.coefficients p scalarOne (read (solve A B m) m) m) :
    Γ ⊢[PRAAx] TerminalLocalCompanion.rows p (rows (read (solve A B m) m) m) m := by
  unfold TerminalLocalCompanion.rows
  ipra_enter [hi] with [h] using [TerminalWeightedLocal.subst_coefficients,subst_rows,subst_read,
    TerminalLocalSolver.subst_solve,RationalGaussianEmbedding.subst_scalarOne]
  ipra_scope i sh Δ shifting [p,A,B,m]
  let F := read (solve A' B' m') m'
  have a := (entry_congr (row_at F m' i hi) (.eqRefl zero)).eqTrans
    (GaussianRationalMonicReduction.singleton_lookup _)
  have b := (unchanged _ (original A' B' m' i hi)).eqSymm
  exact TerminalLocalCoefficient.transfer _ (b.eqTrans (RationalAlgebra.multiply_congr (.eqRefl _) a))
    (TerminalWeightedLocal.get _ _ _ _ _ h hi)

theorem trace_rows (p T m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonsingular T m) (r : Γ ⊢[PRAAx] recurs T m (loss p (hankel T m) m)) :
    Γ ⊢[PRAAx] TerminalLocalCompanion.rows p (rows (modulus T m) m) m :=
  integral_rows _ _ _ _ (modulus_of_traces _ _ _ hp hm hn r)

theorem generator_rows (p A V T m R S : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hu : Γ ⊢[PRAAx] TerminalTraceGenerator.regular A m)
    (hr : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] TerminalTraceClock.comparison (TerminalTraceGenerator.pure A m) V T m (m+m) R S)
    (r : Γ ⊢[PRAAx] recurs T m (loss p (hankel T m) m)) :
    Γ ⊢[PRAAx] TerminalLocalCompanion.rows p (rows (TerminalTraceGenerator.relation A m) m) m :=
  integral_rows _ _ _ _ (generator_integral p A V T m R S hp hm hu hr h r)

#print axioms integral_rows
#print axioms trace_rows
#print axioms generator_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSolver

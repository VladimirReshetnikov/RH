import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartGenerator

/-! Read normalized local integrality at the very rows used when
forming the companion product. No canonical-code premise on the
Gaussian elimination program is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalSupMetric (numeratorOf)
open TerminalNewtonPrefix (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialMonicCompanion (row_shape_at)
open GaussianRationalMonicReduction (singleton_lookup)
open RationalGaussianEmbedding (scalarOne)
open RationalPolynomialBuffersGaussianEmbedding (scaled_lookup)
open RationalPolynomialMultiplicationMatrixGaussianEmbedding
  (normalizedRows normalized_rows_lookup subst_normalizedRows)
open TerminalWeightedLocal (coefficients subst_coefficients)
open TerminalCrossScalar (row_at shaped)
open TerminalTraceGenerator (regular)
open TerminalTraceClock (comparison)
open TerminalTraceRecovery (hankel)
open TerminalLatticeDescent (loss)

theorem normalized_rows (p F m : PTm n) (h : Γ ⊢[PRAAx] coefficients p scalarOne F m) :
    Γ ⊢[PRAAx] TerminalLocalCompanion.rows p (normalizedRows (TerminalCrossScalar.rows F m) m) m := by
  unfold TerminalLocalCompanion.rows
  ipra_enter [hi] with [h] using [subst_coefficients,subst_normalizedRows,TerminalCrossScalar.subst_rows]
  ipra_scope i sh Δ shifting [p,F,m]
  let C := TerminalCrossScalar.rows F' m'
  have len := row_shape_at _ _ _ _ (shaped F' m') hi
  have e := (entry_congr (normalized_rows_lookup C m' i hi) (.eqRefl zero)).eqTrans
    (scaled_lookup _ scalarOne zero (le_congr (.eqRefl _) len.eqSymm (le_refl one)))
  have r := (entry_congr (row_at F' m' i hi) (.eqRefl zero)).eqTrans (singleton_lookup _)
  exact TerminalLocalCoefficient.transfer _ (e.eqTrans (RationalAlgebra.multiply_congr (.eqRefl _) r))
    (TerminalWeightedLocal.get _ _ _ _ _ h hi)

theorem generator_rows (p A V T m R S : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hu : Γ ⊢[PRAAx] regular A m)
    (hr : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] comparison (TerminalTraceGenerator.pure A m) V T m (m+m) R S)
    (r : Γ ⊢[PRAAx] recurs T m (loss p (hankel T m) m)) :
    Γ ⊢[PRAAx] TerminalLocalCompanion.rows p
      (normalizedRows (TerminalCrossScalar.rows (TerminalTraceGenerator.relation A m) m) m) m :=
  normalized_rows _ _ _ (generator_integral p A V T m R S hp hm hu hr h r)

#print axioms normalized_rows
#print axioms generator_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

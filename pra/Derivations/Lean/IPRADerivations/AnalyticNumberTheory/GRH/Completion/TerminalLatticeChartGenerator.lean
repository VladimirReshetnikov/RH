import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceGenerator

/-! Return to the original generator. The approximation proof still
uses only the first 2m entries of the signed trace table. Later terms
enter solely in the recurrence check on the exact integer side. -/

set_option autoImplicit false
set_option maxHeartbeats 180000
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

open RationalGaussianEmbedding (scalarOne)
open RationalIntegerNormalization (integerCode_congr)
open TerminalTraceRecovery (hankel nonsingular modulus trace)
open TerminalLatticeDescent (loss)
open TerminalWeightedLocal (coefficients subst_coefficients)
open TerminalTraceGenerator (regular subst_pure)
open TerminalTraceClock (comparison subst_comparison)

theorem transfer_integral (p U T m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hu : Γ ⊢[PRAAx] nonsingular U m)
    (h : Γ ⊢[PRAAx] extendsTrace U T m)
    (r : Γ ⊢[PRAAx] recurs T m (loss p (hankel T m) m)) :
    Γ ⊢[PRAAx] coefficients p scalarOne (modulus U m) m := by
  unfold nonsingular at hu
  ipra_rw [same_hankel _ _ _ h] at hu using [TerminalInverseColumn.subst_regular]
  ipra_rw [same_modulus _ _ _ h] using [subst_coefficients]
  exact modulus_of_traces _ _ _ hp hm hu r

theorem generator_extends (A V T m R S : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] comparison (TerminalTraceGenerator.pure A m) V T m (m+m) R S) :
    Γ ⊢[PRAAx] extendsTrace (TerminalTraceGenerator.powers A m) T m := by
  unfold extendsTrace
  ipra_enter [hi] with [hr,h] using [subst_comparison,subst_pure,TerminalTraceRecovery.subst_trace,
    TerminalTraceGenerator.subst_powers]
  ipra_scope i sh Δ shifting [A,V,T,m,R,S]
  exact integerCode_congr (TerminalTraceClock.read (TerminalTraceGenerator.pure A' m') V' T' m' (m'+m') R' S' i hr h (le_refl _) hi)

theorem generator_integral (p A V T m R S : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hu : Γ ⊢[PRAAx] regular A m)
    (hr : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] comparison (TerminalTraceGenerator.pure A m) V T m (m+m) R S)
    (r : Γ ⊢[PRAAx] recurs T m (loss p (hankel T m) m)) :
    Γ ⊢[PRAAx] coefficients p scalarOne (TerminalTraceGenerator.relation A m) m :=
  transfer_integral p (TerminalTraceGenerator.powers A m) T m hp hm hu (generator_extends A V T m R S hr h) r

#print axioms generator_extends
#print axioms generator_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

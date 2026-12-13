import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartImpulse

/-! The computed loss is the numerator valuation of the Hankel
determinant, independent of any later columns. -/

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

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalGaussianEmbedding (embed embed_congr embed_zero embed_one scalarZero scalarOne)
open RationalFiniteSum (sum subst_sum sum_well_formed)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at)
open TerminalTraceRecovery (trace subst_trace hankel subst_hankel nonsingular subst_nonsingular modulus subst_modulus)
open TerminalLatticeDescent (hankel_rank hankel_integral loss subst_loss)
open RationalDeterminantPrimeIntegral (integral integral_sum integralTerms integral_multiply)
local notation "vp" => RationalPrimeValuation.value
local notation "prod" => RationalArithmetic.multiply

private theorem loss_bound (p d x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) :
    Γ ⊢[PRAAx] zle (vp p d) (vp p x + ZT.ofNat (vp p d).pos) := by
  have a := RationalDeterminantPrimeIntegral.denominator_valuation_zero p x hp hx
  change Γ ⊢[PRAAx] le ((vp p d).pos + ((vp p x).neg + zero)) ((vp p x).pos + (vp p d).pos + (vp p d).neg)
  have z : Γ ⊢[PRAAx] (vp p x).neg ≐ zero := a
  ipra_le sl (zero_le (vp p x).pos) + sl (zero_le (vp p d).neg) with -natEq z

theorem trace_impulse (p T m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (he : Γ ⊢[PRAAx] lt (pred m) m) (h : Γ ⊢[PRAAx] nonsingular T m) :
    Γ ⊢[PRAAx] impulse response p m (loss p (hankel T m) m) (pairT T m) (pred m) := by
  have pivot := at_pivot p T m hp he h
  refine .andI ?_ ?_
  · ipra_rw [pivot]
    exact hankel_rank _ _ h
  · ipra_enter [_hi,hn] with [hp,he,h,pivot] using [Fermat.subst_prime,subst_nonzero,subst_nonsingular,
      subst_inst2,subst_cost,subst_hankel,subst_loss,subst_zle,RationalPrimeValuation.subst_value]
    ipra_scope i sh Δ shifting [p,T,m]
    refine .andI (after_pivot _ _ _ _ hp he h hn) ?_
    ipra_rw [pivot,response_at T' m' i]
    exact loss_bound _ _ _ hp (moment_integral p' T' m' i hp he h)

#print axioms trace_impulse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

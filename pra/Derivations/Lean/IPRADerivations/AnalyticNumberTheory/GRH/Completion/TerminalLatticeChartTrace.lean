import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotHankel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartGauss

/-! Apply the last row of the integral adjugate to every column
of the extended Hankel table. This gives an integral sequence even
beyond the columns used by the solver. -/

set_option autoImplicit false
set_option maxHeartbeats 100000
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

def cofactor (T m : PTm n) := entry (left (hankel T m) m) (pred m)

def momentBody : PTm 2 :=
  let a := sndT (var 1)
  prod (entry (cofactor (fstT a) (sndT a)) (var 0))
    (trace (fstT a) (var 0 + fstT (var 1)))

def moment (T m j : PTm n) := sum momentBody m (pairT j (pairT T m))
def response : PTm 2 := moment (fstT (var 1)) (sndT (var 1)) (var 0)

ipra_subst cofactor
ipra_subst moment

theorem response_at (T m j : PTm n) :
    Γ ⊢[PRAAx] inst2 response j (pairT T m) ≐ moment T m j := by
  ipra_eval [response]

theorem moment_at (T m i j : PTm n) :
    Γ ⊢[PRAAx] inst2 momentBody i (pairT j (pairT T m)) ≐
      prod (entry (cofactor T m) i) (trace T (i+j)) := by
  ipra_eval [momentBody,subst_trace,subst_cofactor]

theorem moment_integral (p T m j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (he : Γ ⊢[PRAAx] lt (pred m) m) (h : Γ ⊢[PRAAx] nonsingular T m) :
    Γ ⊢[PRAAx] integral p (moment T m j) := by
  have u := integral_left p (hankel T m) m hp (hankel_rank _ _ h) (hankel_integral _ _ _ hp)
  refine integral_sum momentBody _ _ _ hp ?_
  unfold integralTerms
  ipra_enter [hi] with [hp,he,u] using [Fermat.subst_prime,subst_left,subst_hankel,
    RationalDeterminantPrimeIntegral.subst_integralMatrix]
  ipra_scope i sh Δ shifting [p,T,m,j]
  refine TerminalLocalCoefficient.transfer _ (moment_at T' m' i j')
    (integral_multiply _ _ _ hp (TerminalIndexedLattice.at_cell _ _ _ _ _ u he hi) ?_)
  exact .impI ((ValuationMul.not_dvd_one hp.andE₁).wk.impE
    (dvd_congr (RationalIntegerMinorDeterminants.integer_code_denominator _) Prf.hyp0))

def agrees (T m j A k : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
      cell (Syn.shift A) (var 0) (Syn.shift k) ≐ trace (Syn.shift T) (var 0 + Syn.shift j))
ipra_subst agrees [subst_cell,subst_trace,Syn.subst_shift,Syn.shift_subst]

theorem moment_column (T m j A K k : PTm n) (he : Γ ⊢[PRAAx] lt (pred m) m)
    (hk : Γ ⊢[PRAAx] lt k K)
    (h : Γ ⊢[PRAAx] agrees T m j A k) :
    Γ ⊢[PRAAx] moment T m j ≐ cell (rect (left (hankel T m) m) A m m K) (pred m) k := by
  refine Prf.eqTrans ?_ (lookup _ _ _ _ _ _ _ he hk).eqSymm
  apply RationalFiniteSum.sum_ext
  unfold RationalFiniteSum.termwiseEq
  ipra_enter [hi] with [h] using [subst_agrees,RationalFiniteSum.subst_term,subst_left,subst_hankel,subst_columnData,subst_entry]
  ipra_scope i sh Δ shifting [T,m,j,A,k]
  ipra_specialize h at i as u with [hi] using [agrees,subst_trace,subst_cell]
  have a := moment_at (Γ := Δ) T' m' i j'
  have b := column_body_at (Γ := Δ) A' (cofactor T' m') k' i
  exact (RationalGaussianEmbedding.embed_eq_iff _ _).iffMp (embed_congr (a.eqTrans
    ((RationalAlgebra.multiply_congr (.eqRefl _) u.eqSymm).eqTrans b.eqSymm)))

#print axioms moment_integral
#print axioms moment_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

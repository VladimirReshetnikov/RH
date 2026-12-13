import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartModulus

/-! For each shift, read the filtered recurrence sum as a single cell
of the product of the adjugate, the trace window and the coefficient column. -/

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

def windowBody : PTm 3 :=
  trace (fstT (var 2)) (var 0 + (sndT (var 2) + var 1))

def window (T m t : PTm n) := table windowBody m (succ m) (pairT T t)
def monicColumnBody : PTm 3 := relation (fstT (var 2)) (sndT (var 2)) (var 0)
def monicColumn (T m : PTm n) := table monicColumnBody (succ m) one (pairT T m)

ipra_subst window
ipra_subst monicColumn

theorem window_column (T m t j : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] agrees T m (t+j) (window T m t) j := by
  unfold agrees
  ipra_enter [hi] with [hj] using [subst_trace,subst_window,subst_cell]
  ipra_scope i sh Δ shifting [T,m,t,j]
  refine (table_lookup windowBody m' (succ m') (pairT T' t') i j' hi hj).eqTrans ?_
  ipra_eval [windowBody,subst_trace]

theorem coefficient_cell (T m j : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (monicColumn T m) j zero ≐ inst2 monicBody j (pairT T m) := by
  refine (table_lookup monicColumnBody (succ m) one (pairT T m) j zero hj (le_refl one)).eqTrans ?_
  refine Prf.eqTrans ?_ (relation_at T m j).eqSymm
  ipra_eval [monicColumnBody,subst_relation]

def filtered (T m t : PTm n) :=
  rect (left (hankel T m) m) (window T m t) m m (succ m)
ipra_subst filtered

theorem filtered_sum (T m t : PTm n) (he : Γ ⊢[PRAAx] lt (pred m) m) :
    Γ ⊢[PRAAx] sum (piece monicBody response) (succ m) (pairT t (pairT T m)) ≐
      cell (rect (filtered T m t) (monicColumn T m) m (succ m) one) (pred m) zero := by
  refine Prf.eqTrans ?_ (lookup _ _ _ _ _ _ _ he (le_refl one)).eqSymm
  apply RationalFiniteSum.sum_ext
  unfold RationalFiniteSum.termwiseEq
  ipra_enter [hj] with [he] using [RationalFiniteSum.subst_term,subst_filtered,subst_monicColumn,
    subst_columnData,subst_entry]
  ipra_scope j sh Δ shifting [T,m,t]
  have u := (response_at T' m' (t'+j)).eqTrans (moment_column _ _ _ _ _ _ he hj
    (window_column T' m' t' j hj))
  have a := (piece_at (Γ := Δ) monicBody response (pairT T' m') t' j).eqTrans
    ((RationalAlgebra.multiply_congr (coefficient_cell _ _ _ hj).eqSymm u).eqTrans
      (RationalAlgebra.multiply_commutative _ _))
  have b := column_body_at (Γ := Δ) (monicColumn T' m') (entry (filtered T' m' t') (pred m')) zero j
  exact (RationalGaussianEmbedding.embed_eq_iff _ _).iffMp (embed_congr (a.eqTrans b.eqSymm))

#print axioms filtered_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

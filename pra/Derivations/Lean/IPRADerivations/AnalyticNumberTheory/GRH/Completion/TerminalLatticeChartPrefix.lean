import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartRecurrence

/-! An extension of the original 2m traces has exactly the same
Hankel matrix, right hand side and recovered coefficient codes. -/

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
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded entry_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_decode)
open GaussianRationalFiberVandermonde (rowBody tableBody table_body_at table_row)
open TerminalTraceRecovery (hankelBody tail tailBody recover)
open TerminalIndexedMatrix (sameRow)

theorem table_ext (f : PTm 3) (m K x y : PTm n)
    (h : Γ ⊢[PRAAx] same (table f m K x) (table f m K y) m K) :
    Γ ⊢[PRAAx] table f m K x ≐ table f m K y := by
  apply sequence_congr_bounded
  ipra_enter [hi] with [h] using [subst_same,GaussianRationalFiberVandermonde.subst_table]
  ipra_scope i sh Δ shifting [m,K,x,y]
  refine (table_body_at f K' x' i).eqTrans (Prf.eqTrans ?_ (table_body_at f K' y' i).eqSymm)
  apply sequence_congr_bounded
  ipra_enter [hj] with [hi,h] using [subst_same,GaussianRationalFiberVandermonde.subst_table]
  have r := get h hi hj
  exact (sequence_decode (rowBody f) hj).eqSymm.eqTrans
    ((entry_congr (table_row f _ _ _ _ hi).eqSymm (.eqRefl _)).eqTrans
      (r.eqTrans ((entry_congr (table_row f _ _ _ _ hi) (.eqRefl _)).eqTrans (sequence_decode _ hj))))

def extendsTrace (T U m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m + Syn.shift m) ⟶
    trace (Syn.shift T) (var 0) ≐ trace (Syn.shift U) (var 0))
ipra_subst extendsTrace [subst_trace,Syn.subst_shift,Syn.shift_subst]

theorem extend_at {T U m i : PTm n} (h : Γ ⊢[PRAAx] extendsTrace T U m)
    (hi : Γ ⊢[PRAAx] lt i (m+m)) : Γ ⊢[PRAAx] trace T i ≐ trace U i := by
  ipra_elim h at i with [hi] using [extendsTrace,subst_trace]

private theorem h_at (T m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (hankel T m) i j ≐ trace T (i+j) := by
  refine (table_lookup hankelBody m m T i j hi hj).eqTrans ?_
  ipra_eval [hankelBody]

private theorem t_at (T m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (tail T m) i j ≐ RationalArithmetic.negative (trace T (i+m)) := by
  refine (table_lookup tailBody m one (pairT T m) i j hi hj).eqTrans ?_
  ipra_eval [tailBody]

theorem same_hankel (T U m : PTm n) (h : Γ ⊢[PRAAx] extendsTrace T U m) :
    Γ ⊢[PRAAx] hankel T m ≐ hankel U m := by
  apply table_ext
  unfold same sameRow
  ipra_enter [hi,hj] with [h] using [subst_extendsTrace]
  exact (h_at _ _ _ _ hi hj).eqTrans
    ((extend_at h (by ipra_le sl hi + sl (le_of_lt hj))).eqTrans (h_at _ _ _ _ hi hj).eqSymm)

theorem same_tail (T U m : PTm n) (h : Γ ⊢[PRAAx] extendsTrace T U m) :
    Γ ⊢[PRAAx] tail T m ≐ tail U m := by
  apply table_ext
  unfold same sameRow
  ipra_enter [hi,hj] with [h] using [subst_extendsTrace]
  exact (t_at _ _ _ _ hi hj).eqTrans
    ((RationalAlgebra.negative_congr (extend_at h (by ipra_le sl hi))).eqTrans (t_at _ _ _ _ hi hj).eqSymm)

theorem same_modulus (T U m : PTm n) (h : Γ ⊢[PRAAx] extendsTrace T U m) :
    Γ ⊢[PRAAx] modulus T m ≐ modulus U m := by
  unfold modulus TerminalTraceRecovery.recover
  ipra_congr (TerminalInverseColumn.read (TerminalLocalSolver.solve (var 0) (var 1) (var 2)) (var 2) : PTm 3)
    with [same_hankel _ _ _ h,same_tail _ _ _ h,.eqRefl m]

#print axioms same_hankel
#print axioms same_modulus

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartWindow

/-! It suffices to verify the recurrence on consecutive signed traces.
Each window consists of m consecutive rows of m+1 traces and uses the
same recovered monic coefficient column. -/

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
open GaussianRationalHorner (qzero)
open GaussianRationalMatrixFiniteSums (sum_zero_of_terms scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalWeightedLocal (coefficients)

def nullColumn (A m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ cell (Syn.shift A) (var 0) zero ≐ scalarZero)

def recurs (T m d : PTm n) :=
  Fm.all (le (var 0 + Syn.shift m) (spanLength (Syn.shift m) (Syn.shift d)) ⟶
    nullColumn (rect (window (Syn.shift T) (Syn.shift m) (var 0))
      (monicColumn (Syn.shift T) (Syn.shift m)) (Syn.shift m) (succ (Syn.shift m)) one) (Syn.shift m))

ipra_subst nullColumn [subst_cell,Syn.subst_shift,Syn.shift_subst]
ipra_subst recurs [subst_nullColumn,subst_window,subst_monicColumn,subst_spanLength,subst_rect,
  Syn.subst_shift,Syn.shift_subst]

private theorem kill (L A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (h : Γ ⊢[PRAAx] nullColumn A m) :
    Γ ⊢[PRAAx] cell (rightMap (matrix L m m) (matrix A m one) m m one) i zero ≐ qzero := by
  refine (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqTrans ?_
  apply sum_zero_of_terms
  ipra_enter [hk] with [h] using [subst_nullColumn,subst_scalarData,RationalRowSpanGaussianEmbedding.subst_matrix]
  ipra_specialize h at (var 0) as u with [hk] using [nullColumn,subst_cell]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) ((RationalRowSpanGaussianEmbedding.matrix_lookup _ _ _ _ _ hk (le_refl one)).eqTrans
      ((embed_congr u).eqTrans embed_zero))).eqTrans (qmul_zero_right _))

theorem vanish (L A C m n' i : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] nullColumn (rect A C m n' one) m) :
    Γ ⊢[PRAAx] embed (cell (rect (rect L A m m n') C m n' one) i zero) ≐ qzero := by
  have x := multiply (lift_rect (Γ := Γ) L A m m n') (refl (matrix C n' one) n' one)
  have y := multiply (refl (Γ := Γ) (matrix L m m) m m) (symm (lift_rect A C m n' one))
  have e := trans (trans x (assoc _ _ _ _ _ _ _)) y
  exact (embedded _ _ _ _ _ _ _ hi (le_refl one)).eqTrans
    ((get e hi (le_refl one)).eqTrans (kill _ _ _ _ hi h))

theorem from_traces (T m d : PTm n) (he : Γ ⊢[PRAAx] lt (pred m) m)
    (h : Γ ⊢[PRAAx] recurs T m d) :
    Γ ⊢[PRAAx] annihilates monicBody response m d (pairT T m) := by
  unfold annihilates
  ipra_enter [ht] with [he,h] using [subst_recurs,subst_sum,subst_spanLength]
  ipra_scope t sh Δ shifting [T,m,d]
  ipra_specialize h at t as a with [ht] using [recurs,subst_nullColumn,subst_window,
    subst_monicColumn,subst_spanLength,subst_rect]
  refine canonical_equal_of_embedding _ _ (sum_well_formed _ _ _)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one)) ?_
  exact (embed_congr (filtered_sum T' m' t he)).eqTrans
    ((vanish _ _ _ _ _ _ he a).eqTrans embed_zero.eqSymm)

theorem modulus_of_traces (p T m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] nonsingular T m)
    (r : Γ ⊢[PRAAx] recurs T m (loss p (hankel T m) m)) :
    Γ ⊢[PRAAx] coefficients p scalarOne (modulus T m) m :=
  modulus_integral p T m hp (Common.pos_of_one_le hm).eqSymm h
    (from_traces _ _ _ (Common.pred_lt (Common.pos_of_one_le hm)) r)

#print axioms vanish
#print axioms from_traces
#print axioms modulus_of_traces

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceRecovery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotProbe

/-! Specialize the unit-column criterion to the integral Hankel matrix
of the trace solver. The determinant loss is paid only once. -/

set_option autoImplicit false
set_option maxHeartbeats 325000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalArithmetic (select select_one select_zero subst_select)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalMatrixProductDeterminant (product subst_product)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open TerminalLocalReplacement (replace subst_replace)
open TerminalNewtonPrefix (subst_zle)
open TerminalIndexedCompanion (unit subst_unit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalIndexedColumn (equal subst_equal)
open TerminalIndexedLattice (walk subst_walk at_cell)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow subst_integralMatrix)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalHorner (qmul)
open RationalGaussianEmbedding (embed embed_multiply embed_congr embed_zero embed_canonical)
open RationalPrimeValuation (ratio subst_ratio)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexedMatrix (same sameRow lift mul symm trans compose refl lift_product subst_lift subst_same)
open TerminalIndexedRatio (clock subst_clock)
open TerminalLatticeSpan (generated subst_generated all_agree)
open TerminalLocalDiagonal (diagonal subst_diagonal)
open TerminalIndexSplit (scaleMatrix subst_scaleMatrix)
open RationalMonicScalarNorm (multiplicationMatrix multiplication_matrix_entry subst_multiplicationMatrix)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalMatrixProductDeterminant (product_cell)
open TerminalLocalRemainder (iterate shape subst_iterate)
open TerminalLocalCompanion (rows subst_rows)
open TerminalTraceRecovery (hankel hankelBody subst_hankel nonsingular)
open TerminalLatticeChart (cost)
open GaussianRationalFiberVandermonde (table_lookup)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem entry_integer (p T i : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (TerminalTraceRecovery.trace T i) :=
  .impI ((ValuationMul.not_dvd_one hp.andE₁).wk.impE
    (dvd_congr (RationalIntegerMinorDeterminants.integer_code_denominator _) Prf.hyp0))

theorem hankel_integral (p T m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralMatrix p (hankel T m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp] using [subst_hankel,Fermat.subst_prime]
  ipra_scope [i,j] sh Δ shifting [T,m]
  refine TerminalLocalCoefficient.transfer _ ?_ (entry_integer _ T' (i+j) hp)
  refine (table_lookup hankelBody m' m' T' i j hi hj).eqTrans ?_
  ipra_eval [hankelBody]

theorem hankel_rank (T m : PTm n) (h : Γ ⊢[PRAAx] nonsingular T m) :
    Γ ⊢[PRAAx] nonzero (cost (hankel T m) m) := by
  let C := hankel T m
  have hn := GaussianScalarDeterminantFullRank.scalar_det_nonzero_of_rank _ _
    (RationalRowSpanGaussianEmbedding.matrix_shape C m m) h
  ipra_rw [TerminalLatticeChart.cost_eq] using [subst_nonzero]
  refine TerminalInverseRank.nonzero_of_ne_zero _ (.impI (hn.wk.impE ?_))
  exact (RationalScalarDeterminantGaussianEmbedding.determinant_embedding C m).eqSymm.eqTrans Prf.hyp0

theorem hankel_digits (p F G X T m a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hx : Γ ⊢[PRAAx] generated p F G X m a b)
    (f : Γ ⊢[PRAAx] rows p F m)
    (hn : Γ ⊢[PRAAx] nonsingular T m)
    (h : Γ ⊢[PRAAx] probes p (hankel T m) X m) :
    Γ ⊢[PRAAx] digits p F G m a b (loss p (hankel T m) m) :=
  from_probes _ _ _ _ _ _ _ _ hp hm len hf hx f (hankel_rank _ _ hn) (hankel_integral _ _ _ hp) h

#print axioms hankel_integral
#print axioms hankel_rank
#print axioms hankel_digits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent

import IPRADerivations.Algebra.FiniteSeries.RationalTraceExpansion
import IPRADerivations.Algebra.FiniteSeries.RationalWordAverage
import IPRADerivations.Algebra.FiniteSeries.RationalMatrixReduction

/-! # A separate rational prefactor in every trace coordinate

Apply a word read with a common right factor and denominator to each
row of a matrix. The trace of the answers is the same word read with
a single prefactor, independent of the word and the right factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_congr)
open RationalArithmetic (subst_multiply)
open RationalNaturalFractions (unitWeight subst_unitWeight inverseNat subst_inverseNat)
open RationalConvolutionLinear (scaleWeights subst_scaleWeights weightedTable subst_weightedTable
  integralFamily weighted_table_integral integral_scale_weights)
open RationalPolynomialPrimeIntegral (coefficients subst_coefficients)
open RationalDeterminantPrimeIntegral (integral_normalize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prefactorRow : PTm 2 :=
  entry (sndT (var 1)) (traceIndex (fstT (var 1)) (var 0))

theorem prefactor_row_at (A s i : PTm n) :
    Γ ⊢[PRAAx] inst2 prefactorRow i (pairT s A) ≐ entry A (traceIndex s i) := by
  ipra_congr (entry (var 0) (traceIndex (var 1) (var 2)) : PTm 3)
    with [snd_pair s A,fst_pair s A,.eqRefl i] using [prefactorRow,inst2,subst_entry,subst_traceIndex]

def tracePrefactor (s A N : PTm n) :=
  weightedTable prefactorRow (scaleWeights (inverseNat s) (traceFactors s) (succ (succ s)))
    (pairT s A) (succ (succ s)) N
ipra_subst tracePrefactor [subst_weightedTable,subst_scaleWeights,subst_inverseNat,subst_traceFactors]

theorem integral_trace_prefactor (p s A N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] le one s) (unit : Γ ⊢[PRAAx] neg (dvd p s))
    (ha : Γ ⊢[PRAAx] integralRows p A (succ s) N) :
    Γ ⊢[PRAAx] coefficients p (tracePrefactor s A N) N := by
  refine weighted_table_integral _ _ _ _ _ _ hp
    (integral_scale_weights _ _ _ _ hp (integral_normalize _ _ _ hp hs unit)
      (integral_trace_factors _ _ hp)) ?_
  unfold integralFamily
  ipra_enter [hi] with [ha] using [subst_integralRows,subst_coefficients,subst_inst2,subst_pairT]
  ipra_rw [prefactor_row_at] using [subst_coefficients]
  ipra_scope i sh Δ shifting [s]
  have h := trace_index_lt s' i hi
  ipra_specialize ha at (traceIndex s' i) as v with [h] using [integralRows,subst_coefficients,subst_entry]
  exact v

def coordinateWordReads (s d L A B r e t c Y : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift s)) ⟶
    entry (Syn.shift Y) (var 0) ≐ unitWeight (wordPowerRead (Syn.shift d) (Syn.shift L)
      (rationalWordTable (Syn.shift d) (Syn.shift L) (entry (Syn.shift A) (var 0)))
      (Syn.shift B) (Syn.shift r) (Syn.shift e) (Syn.shift t)) (Syn.shift c))
ipra_subst coordinateWordReads [subst_entry,subst_unitWeight,subst_wordPowerRead,
  subst_rationalWordTable,Syn.subst_shift,Syn.shift_subst]

theorem coordinate_trace_terms (s d L A B r e t c Y : PTm n)
    (reads : Γ ⊢[PRAAx] coordinateWordReads s d L A B r e t c Y) :
    Γ ⊢[PRAAx] wordPowerTerms prefactorRow traceSummand d L (traceFactors s) (pairT s A)
      (succ (succ s)) B r e t c (pairT s Y) := by
  unfold wordPowerTerms
  ipra_enter [hi] with [reads] using [subst_coordinateWordReads,subst_inst2,subst_entry,subst_traceFactors,
    subst_pairT,subst_multiply,subst_unitWeight,subst_wordPowerRead,subst_rationalWordTable]
  refine (trace_summand_at _ _ _).eqTrans
    (multiply_congr (trace_factor_at _ _ hi).eqSymm ?_)
  ipra_rw [prefactor_row_at] using [subst_unitWeight,subst_wordPowerRead,subst_rationalWordTable]
  ipra_scope i sh Δ shifting [s]
  have h := trace_index_lt s' i hi
  ipra_specialize reads at (traceIndex s' i) as v with [h] using [coordinateWordReads,subst_entry,subst_unitWeight,
    subst_wordPowerRead,subst_rationalWordTable]
  exact v

theorem coordinate_trace_read (s d L A B r e t c Y : PTm n)
    (w : Γ ⊢[PRAAx] word d L e t) (ht : Γ ⊢[PRAAx] le t d)
    (reads : Γ ⊢[PRAAx] coordinateWordReads s d L A B r e t c Y) :
    let P := tracePrefactor s A (wordBlock d L)
    Γ ⊢[PRAAx] rationalTrace Y s ≐
      unitWeight (wordPowerRead d L (rationalWordTable d L P) B r e t) c := by
  intro P
  exact (rational_trace_expansion _ _).eqTrans
    (averaged_word_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ w ht
      (coordinate_trace_terms _ _ _ _ _ _ _ _ _ _ reads))

#print axioms integral_trace_prefactor
#print axioms coordinate_trace_terms
#print axioms coordinate_trace_read

end LeanProofs.IPRA.Algebra.FiniteSeries

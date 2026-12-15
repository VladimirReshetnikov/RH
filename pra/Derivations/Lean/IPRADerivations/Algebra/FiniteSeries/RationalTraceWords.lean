import IPRADerivations.Algebra.FiniteSeries.RationalTraceSum
import IPRADerivations.Algebra.FiniteSeries.RationalTraceWeights
import IPRADerivations.Algebra.FiniteSeries.RationalWordAverage

/-! # Rational word reads with vector weights

The data supply a sum of vectors, with each coordinate of the weight
scaled by a common rational word read. Take a single trace after
summation. The resulting prefactor uses the same scalar weights at
every word. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArithmetic (subst_multiply)
open RationalNaturalFractions (unitWeight subst_unitWeight inverseNat)
open RationalConvolutionLinear (scaleWeights subst_scaleWeights weightedTable integralFamily)
open RationalDeterminantPrimeIntegral (integralTerms)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2)

theorem integral_sample_traces (p t T u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] le one t) (unit : Γ ⊢[PRAAx] neg (dvd p t))
    (h : Γ ⊢[PRAAx] integralFamily g p u T (succ t)) :
    Γ ⊢[PRAAx] integralTerms (sampleTrace g) p (pairT t u) T := by
  unfold integralTerms
  ipra_enter [hi] with [hp,ht,unit] using [AnalyticNumberTheory.Fermat.subst_prime,dvd,subst_pairT,
    RationalDeterminantPrimeIntegral.subst_integral,subst_inst2]
  exact integral_congr _ (sample_trace_at _ _ _ _)
    (rational_trace_integral _ _ _ hp ht unit (h.allOpen.wk.impE hi))

def vectorWordTerms (d L W A T B r e t c y s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift T) ⟶
    inst2 g (var 0) (Syn.shift y) ≐ scaleWeights
      (unitWeight (wordPowerRead (Syn.shift d) (Syn.shift L)
        (rationalWordTable (Syn.shift d) (Syn.shift L) (inst2 f (var 0) (Syn.shift A)))
        (Syn.shift B) (Syn.shift r) (Syn.shift e) (Syn.shift t)) (Syn.shift c))
      (entry (Syn.shift W) (var 0)) (succ (Syn.shift s)))
ipra_subst vectorWordTerms [subst_inst2,subst_scaleWeights,subst_unitWeight,subst_wordPowerRead,
  subst_rationalWordTable,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem trace_word_terms (d L W A T B r e t c y s : PTm n)
    (terms : Γ ⊢[PRAAx] vectorWordTerms f g d L W A T B r e t c y s) :
    Γ ⊢[PRAAx] wordPowerTerms f (sampleTrace g) d L (traceWeights W T s) A T B r e t c (pairT s y) := by
  unfold wordPowerTerms
  ipra_enter [hi] using [subst_inst2,subst_entry,subst_pairT,subst_traceWeights,
    subst_multiply,subst_unitWeight,subst_wordPowerRead,subst_rationalWordTable]
  refine (sample_trace_at g _ _ _).eqTrans ?_
  ipra_rw [terms.allOpen.wk.impE hi] using [subst_rationalTrace]
  exact (rational_trace_scaled _ _ _).eqTrans ((multiply_commutative _ _).eqTrans
    (multiply_congr (trace_weight_at _ _ _ _ hi).eqSymm (.eqRefl _)))

theorem traced_word_sum (d L W A T B r e t c y s M : PTm n)
    (w : Γ ⊢[PRAAx] word d L e t) (ht : Γ ⊢[PRAAx] le t d)
    (terms : Γ ⊢[PRAAx] vectorWordTerms f g d L W A T B r e t c y s) :
    let P := weightedTable f (scaleWeights (inverseNat M) (traceWeights W T s) T) A T (wordBlock d L)
    Γ ⊢[PRAAx] unitWeight (rationalTrace (coordinateSum g T (succ s) y) s) M ≐
      unitWeight (wordPowerRead d L (rationalWordTable d L P) B r e t) c := by
  intro P
  exact (multiply_congr (rational_trace_sum _ _ _ _) (.eqRefl _)).eqTrans
    (averaged_word_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ w ht
      (trace_word_terms _ _ _ _ _ _ _ _ _ _ _ _ _ _ terms))

#print axioms integral_sample_traces
#print axioms trace_word_terms
#print axioms traced_word_sum

end LeanProofs.IPRA.Algebra.FiniteSeries

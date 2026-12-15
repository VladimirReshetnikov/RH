import IPRADerivations.Algebra.FiniteSeries.RationalCoordinatePrefactor
import IPRADerivations.Algebra.FiniteSeries.RationalTraceWords
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants

/-! # A finite family of coordinate-dependent prefactors

A sample consists of a matrix with one row of prefactor coefficients
per coordinate. Trace each matrix independently, then add the results
with unit scalar weights. -/

set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply_guard subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalNaturalFractions (subst_unitWeight)
open RationalConvolutionLinear (integralFamily)
open RationalPolynomialPrimeIntegral (coefficients subst_coefficients)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalDeterminantPrimeIntegral (integral_normalize subst_integral)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitWeights (T : PTm n) := sequence (var 1) T scalarOne
ipra_subst unitWeights [subst_sequence,subst_scalarOne]

theorem unit_weight_at (T j : PTm n) (hj : Γ ⊢[PRAAx] lt j T) :
    Γ ⊢[PRAAx] entry (unitWeights T) j ≐ scalarOne := by
  exact (sequence_decode (var 1) (x := scalarOne) hj).eqTrans (by ipra_eval [])

theorem unit_weights_integral (p T : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] coefficients p (unitWeights T) T := by
  unfold coefficients
  ipra_enter [hi] with [hp] using [Fermat.subst_prime,subst_integral,subst_entry,subst_unitWeights]
  exact integral_congr _ (unit_weight_at _ _ hi)
    (integral_normalize _ _ _ hp (le_refl _) (ValuationMul.not_dvd_one hp.andE₁))

def traceFamilyData (s A N : PTm n) := pairT s (pairT A N)
ipra_subst traceFamilyData

def traceFamily : PTm 2 :=
  let z := sndT (var 1)
  tracePrefactor (fstT (var 1)) (entry (fstT z) (var 0)) (sndT z)

theorem trace_family_at (s A N j : PTm n) :
    Γ ⊢[PRAAx] inst2 traceFamily j (traceFamilyData s A N) ≐ tracePrefactor s (entry A j) N := by
  have h : Γ ⊢[PRAAx] sndT (pairT s (pairT A N)) ≐ pairT A N := snd_pair _ _
  ipra_congr (tracePrefactor (var 0) (entry (var 1) (var 2)) (var 3) : PTm 4)
    with [fst_pair s (pairT A N),h.fstE,.eqRefl j,h.sndE]
    using [inst2,traceFamily,traceFamilyData,subst_tracePrefactor,subst_entry]

def integralMatrices (p A T m N : PTm n) := Fm.all (lt (var 0) (Syn.shift T) ⟶
  integralRows (Syn.shift p) (entry (Syn.shift A) (var 0)) (Syn.shift m) (Syn.shift N))
ipra_subst integralMatrices [subst_integralRows,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem integral_trace_family (p s A T N : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hs : Γ ⊢[PRAAx] le one s) (unit : Γ ⊢[PRAAx] neg (dvd p s))
    (ha : Γ ⊢[PRAAx] integralMatrices p A T (succ s) N) :
    Γ ⊢[PRAAx] integralFamily traceFamily p (traceFamilyData s A N) T N := by
  unfold integralFamily
  ipra_enter [hj] with [hp,hs,unit] using [Fermat.subst_prime,dvd,subst_inst2,subst_coefficients,
    subst_traceFamilyData]
  ipra_rw [trace_family_at] using [subst_coefficients]
  exact integral_trace_prefactor _ _ _ _ hp hs unit (ha.allOpen.wk.impE hj)

def matrixWordTerms (g : PTm 2) (s d L A T B r e t c y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift T) ⟶
    coordinateWordReads (Syn.shift s) (Syn.shift d) (Syn.shift L) (entry (Syn.shift A) (var 0))
      (Syn.shift B) (Syn.shift r) (Syn.shift e) (Syn.shift t) (Syn.shift c)
      (inst2 g (var 0) (Syn.shift y)))
ipra_subst matrixWordTerms [subst_coordinateWordReads,subst_inst2,subst_entry,Syn.subst_shift,Syn.shift_subst]

private theorem response_congr (d L B r e t c : PTm n) {A A' : PTm n}
    (h : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] RationalNaturalFractions.unitWeight
        (wordPowerRead d L (rationalWordTable d L A) B r e t) c ≐
      RationalNaturalFractions.unitWeight
        (wordPowerRead d L (rationalWordTable d L A') B r e t) c := by
  ipra_rw [h] using [subst_unitWeight,subst_wordPowerRead,subst_rationalWordTable]

theorem matrix_trace_terms (g : PTm 2) (s d L A T B r e t c y : PTm n)
    (w : Γ ⊢[PRAAx] word d L e t) (ht : Γ ⊢[PRAAx] le t d)
    (terms : Γ ⊢[PRAAx] matrixWordTerms g s d L A T B r e t c y) :
    Γ ⊢[PRAAx] wordPowerTerms traceFamily (sampleTrace g) d L (unitWeights T)
      (traceFamilyData s A (wordBlock d L)) T B r e t c (pairT s y) := by
  unfold wordPowerTerms
  ipra_enter [hj] with [w,ht] using [subst_word,subst_inst2,subst_entry,subst_unitWeights,
    subst_traceFamilyData,subst_wordBlock,subst_pairT,subst_multiply,subst_unitWeight,
    subst_wordPowerRead,subst_rationalWordTable]
  have read := coordinate_trace_read _ _ _ _ _ _ _ _ _ _ w ht (terms.allOpen.wk.impE hj)
  refine (sample_trace_at _ _ _ _).eqTrans (read.eqTrans ?_)
  refine Prf.eqTrans ?_ (multiply_congr (unit_weight_at _ _ hj).eqSymm
    (response_congr _ _ _ _ _ _ _ (trace_family_at _ _ _ _).eqSymm))
  exact (RationalSumConstants.multiply_one_right _ (multiply_guard _ _)).eqSymm.eqTrans
    (multiply_commutative _ _)

#print axioms unit_weights_integral
#print axioms integral_trace_family
#print axioms matrix_trace_terms

end LeanProofs.IPRA.Algebra.FiniteSeries

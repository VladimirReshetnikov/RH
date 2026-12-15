import IPRADerivations.Algebra.FiniteSeries.RationalBasisSums
import IPRADerivations.Algebra.FiniteSeries.RationalPhaseWords

/-! # A cyclic vector multiplier before tracing a word coefficient

The multiplier may have arbitrary rational coordinates. Its action
on a vector is a linear combination of the cyclic phases. Perform
this same combination on the phase prefactors, once for all words. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open FiniteAlgebra
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_congr)
open RationalArithmetic (subst_multiply)
open RationalConvolutionLinear (integralFamily weightedTable subst_weightedTable weighted_table_integral)
open RationalPolynomialPrimeIntegral (coefficients subst_coefficients)
open RationalNaturalFractions (unitWeight subst_unitWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseTraces : PTm 2 :=
  let s := fstT (fstT (var 1))
  let N := sndT (fstT (var 1))
  tracePrefactor s (phaseRows (succ s) N (var 0) (sndT (var 1))) N

theorem phase_traces_at (s N V i : PTm n) :
    Γ ⊢[PRAAx] inst2 phaseTraces i (pairT (pairT s N) V) ≐
      tracePrefactor s (phaseRows (succ s) N i V) N := by
  have a := fst_pair (Γ := Γ) (pairT s N) V
  ipra_congr (tracePrefactor (var 0)
      (phaseRows (succ (var 0)) (var 1) (var 2) (var 3)) (var 1) : PTm 4)
    with [a.fstE,a.sndE,.eqRefl i,snd_pair _ V]
    using [inst2,phaseTraces,subst_tracePrefactor,subst_phaseRows]

def vectorPrefactor (s N X V : PTm n) :=
  weightedTable phaseTraces X (pairT (pairT s N) V) (succ s) N
ipra_subst vectorPrefactor [subst_weightedTable]

theorem integral_vector_prefactor (p s N X V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (unit : Γ ⊢[PRAAx] neg (dvd p s)) (hx : Γ ⊢[PRAAx] coefficients p X (succ s))
    (hv : Γ ⊢[PRAAx] integralRows p V N (succ s)) :
    Γ ⊢[PRAAx] coefficients p (vectorPrefactor s N X V) N := by
  refine weighted_table_integral _ _ _ _ _ _ hp hx ?_
  unfold integralFamily
  ipra_enter [_hi] with [hp,hs,unit,hv] using [subst_prime,subst_integralRows,subst_coefficients,
    subst_inst2,subst_pairT]
  ipra_rw [phase_traces_at] using [subst_coefficients]
  exact integral_trace_prefactor _ _ _ _ hp hs unit (integral_phase_rows _ _ _ _ _ hp hv)

theorem phase_basis_trace (s X Z i : PTm n) :
    let m := succ s
    Γ ⊢[PRAAx] inst2 (sampleTrace basisActions) i (pairT s (basisData (cyclicTensor m) m X Z)) ≐
      RationalArithmetic.multiply (entry X i) (rationalTrace (phaseVector m i Z) s) := by
  intro m
  refine (sample_trace_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (rational_trace_scaled _ _ _))
  ipra_rw [basis_action_at] using [subst_rationalTrace]

theorem vector_prefactor_terms (s d L X V B r e t c Z : PTm n)
    (w : Γ ⊢[PRAAx] word d L e t) (ht : Γ ⊢[PRAAx] le t d)
    (h : Γ ⊢[PRAAx] coordinateWordReads s d L
      (phaseRows (succ s) (wordBlock d L) zero V) B r e t c Z) :
    let m := succ s
    Γ ⊢[PRAAx] wordPowerTerms phaseTraces (sampleTrace basisActions) d L X
      (pairT (pairT s (wordBlock d L)) V) m B r e t c (pairT s (basisData (cyclicTensor m) m X Z)) := by
  dsimp only [wordPowerTerms]
  ipra_enter [hi] with [w,ht,h] using [subst_coordinateWordReads,subst_phaseRows,subst_entry,
    subst_inst2,subst_unitWeight,subst_multiply,subst_wordPowerRead,subst_rationalWordTable,
    subst_pairT,subst_basisData,subst_cyclicTensor,subst_wordBlock]
  refine (phase_basis_trace _ _ _ _).eqTrans (multiply_congr (.eqRefl _) ?_)
  refine (coordinate_trace_read _ _ _ _ _ _ _ _ _ _ w ht
    (phase_word_reads _ _ _ _ _ _ _ _ _ _ _ _ hi h)).eqTrans ?_
  ipra_rw [phase_traces_at] using [subst_unitWeight,subst_wordPowerRead,subst_rationalWordTable]

theorem vector_prefactor_read (s d L X V B r e t c Z : PTm n)
    (w : Γ ⊢[PRAAx] word d L e t) (ht : Γ ⊢[PRAAx] le t d)
    (h : Γ ⊢[PRAAx] coordinateWordReads s d L
      (phaseRows (succ s) (wordBlock d L) zero V) B r e t c Z) :
    let m := succ s
    Γ ⊢[PRAAx] rationalTrace (rationalProduct (cyclicTensor m) m X Z) s ≐
      unitWeight (wordPowerRead d L (rationalWordTable d L
        (vectorPrefactor s (wordBlock d L) X V)) B r e t) c := by
  intro m
  ipra_rw [product_basis_sum] using [subst_rationalTrace]
  exact (rational_trace_sum _ _ _ _).eqTrans
    (weighted_word_sum _ _ _ _ _ _ _ _ _ _ _ _ _ w ht
      (vector_prefactor_terms _ _ _ _ _ _ _ _ _ _ _ w ht h))

#print axioms integral_vector_prefactor
#print axioms vector_prefactor_read

end LeanProofs.IPRA.Algebra.FiniteSeries

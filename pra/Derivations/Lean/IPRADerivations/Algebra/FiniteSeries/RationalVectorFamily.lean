import IPRADerivations.Algebra.FiniteSeries.RationalWeightedPhase
import IPRADerivations.Algebra.FiniteSeries.RationalPhaseFamily

/-! # Families of vector multipliers in a cyclic algebra

Each sample has one fixed multiplier and one matrix of vector
coefficients. Only the parameters of the word read vary. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open FiniteAlgebra
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply_guard subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalNaturalFractions (subst_unitWeight)
open RationalConvolutionLinear (integralFamily)
open RationalPolynomialPrimeIntegral (subst_coefficients)
open private response_congr from IPRADerivations.Algebra.FiniteSeries.RationalTraceFamily

variable {n : ℕ} {Γ : List (Fm PTm n)}

def vectorFamily : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  vectorPrefactor (fstT a) (sndT a) (entry (fstT b) (var 0)) (entry (sndT b) (var 0))

theorem vector_family_at (s N X V i : PTm n) :
    Γ ⊢[PRAAx] inst2 vectorFamily i (phaseData s N X V) ≐
      vectorPrefactor s N (entry X i) (entry V i) := by
  have a := fst_pair (Γ := Γ) (pairT s N) (pairT X V)
  have b := snd_pair (Γ := Γ) (pairT s N) (pairT X V)
  ipra_congr (vectorPrefactor (var 0) (var 1) (entry (var 2) (var 3)) (entry (var 4) (var 3)) : PTm 5)
    with [a.fstE,a.sndE,b.fstE,.eqRefl i,b.sndE]
    using [inst2,vectorFamily,phaseData,subst_vectorPrefactor,subst_entry]

theorem integral_vector_family (p s N X V T : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] le one s) (unit : Γ ⊢[PRAAx] neg (dvd p s))
    (hx : Γ ⊢[PRAAx] integralRows p X T (succ s))
    (hv : Γ ⊢[PRAAx] integralMatrices p V T N (succ s)) :
    Γ ⊢[PRAAx] integralFamily vectorFamily p (phaseData s N X V) T N := by
  unfold integralFamily
  ipra_enter [hi] with [hp,hs,unit] using [subst_prime,dvd,subst_inst2,subst_coefficients,subst_phaseData]
  ipra_rw [vector_family_at] using [subst_coefficients]
  exact integral_vector_prefactor _ _ _ _ _ hp hs unit (hx.allOpen.wk.impE hi) (hv.allOpen.wk.impE hi)

def vectorSample (m N X V u : PTm n) :=
  rationalProduct (cyclicTensor m) m X (wordReadVector m (phaseRows m N zero V) u)
ipra_subst vectorSample [subst_rationalProduct,subst_cyclicTensor,subst_wordReadVector,subst_phaseRows]

def vectorSamples : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  vectorSample (fstT a) (sndT a) (entry (fstT b) (var 0)) (entry (sndT b) (var 0)) (sndT (var 1))

theorem vector_sample_at (m N K V u i : PTm n) :
    Γ ⊢[PRAAx] inst2 vectorSamples i (pairT (phaseData m N K V) u) ≐
      vectorSample m N (entry K i) (entry V i) u := by
  have h := fst_pair (Γ := Γ) (pairT (pairT m N) (pairT K V)) u
  ipra_congr (vectorSample (var 0) (var 1) (entry (var 2) (var 3)) (entry (var 4) (var 3))
      (var 5) : PTm 6)
    with [h.fstE.fstE,h.fstE.sndE,h.sndE.fstE,.eqRefl i,h.sndE.sndE,snd_pair _ u]
    using [inst2,vectorSamples,phaseData,subst_vectorSample,subst_entry]

theorem vector_word_terms (s d L X V T B r e t c : PTm n)
    (w : Γ ⊢[PRAAx] word d L e t) (ht : Γ ⊢[PRAAx] le t d) :
    let N := wordBlock d L
    Γ ⊢[PRAAx] wordPowerTerms vectorFamily (sampleTrace vectorSamples) d L (unitWeights T)
      (phaseData s N X V) T B r e t c
      (pairT s (pairT (phaseData (succ s) N X V) (readParams d L B r e t c))) := by
  dsimp only [wordPowerTerms]
  ipra_enter [hi] with [w,ht] using [subst_word,subst_inst2,subst_entry,subst_unitWeights,
    subst_phaseData,subst_wordBlock,subst_pairT,subst_readParams,subst_multiply,subst_unitWeight,
    subst_wordPowerRead,subst_rationalWordTable]
  refine (sample_trace_at _ _ _ _).eqTrans ?_
  ipra_rw [vector_sample_at] using [subst_rationalTrace]
  refine Prf.eqTrans ?_ (multiply_congr (unit_weight_at _ _ hi).eqSymm
    (response_congr _ _ _ _ _ _ _ (vector_family_at _ _ _ _ _).eqSymm))
  refine Prf.eqTrans ?_ ((RationalSumConstants.multiply_one_right _ (multiply_guard _ _)).eqSymm.eqTrans
    (multiply_commutative _ _))
  exact vector_prefactor_read _ _ _ _ _ _ _ _ _ _ _ w ht (word_read_vector _ _ _ _ _ _ _ _ _)

#print axioms integral_vector_family
#print axioms vector_word_terms

end LeanProofs.IPRA.Algebra.FiniteSeries

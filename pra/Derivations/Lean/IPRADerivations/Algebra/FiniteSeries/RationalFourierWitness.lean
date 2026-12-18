import IPRADerivations.Algebra.FiniteSeries.RationalCyclotomicFourier
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.SumWitness

/-! # Selecting a Fourier sample at a finite prime

A nonzero trace has a normalized Fourier sample with valuation no
greater than its own. Both the frequency and its inverse phase are
computed. The prime used for the valuation may be the transform length. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_congr)
open RationalDivision (rationalEq_of_eq)
open RationalNaturalFractions (inverseNat unitWeight)
open RationalPrimeValuation (nonzero value congr_value)
open RationalPrimeValuationOrder (minValScan subst_minValScan witness_of_scaled_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s b N V Y u : PTm n}

def traceMinimum (g : PTm 2) (p s N x : PTm n) :=
  minValScan (sampleTrace g) p N (pairT s x)

ipra_subst traceMinimum [subst_minValScan,subst_pairT]

private theorem witness_congr {i x y z : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] lt i N ⋏ nonzero x ⋏ zle (value p x) (value p z))
    (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] lt i N ⋏ nonzero y ⋏ zle (value p y) (value p z) := by
  have v := congr_value p y x hp h.andE₂.andE₁ (rationalEq_of_eq e.eqSymm)
  refine .andI h.andE₁ (.andI v.andE₁ ?_)
  ipra_zle zsl h.andE₂.andE₂ with -ZT.toZ_eq v.andE₂

theorem trace_witness (g : PTm 2) (s N x M : PTm n) {y : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (nz : Γ ⊢[PRAAx] nonzero y)
    (eq : Γ ⊢[PRAAx] y ≐ unitWeight (rationalTrace (coordinateSum g N (succ s) x) s) M) :
    let i := traceMinimum g p s N x
    let t := unitWeight (rationalTrace (inst2 g i x) s) M
    Γ ⊢[PRAAx] lt i N ⋏ nonzero t ⋏ zle (value p t) (value p y) := by
  intro i t
  have step := eq.eqTrans (multiply_congr (rational_trace_sum g N s x) (.eqRefl (inverseNat M)))
  have h := witness_of_scaled_sum hp nz (rationalEq_of_eq step)
  exact witness_congr hp h (multiply_congr (sample_trace_at g i s x) (.eqRefl (inverseNat M)))

def frequencyIndex (p s b Y : PTm n) :=
  traceMinimum inverseTransformBody p s (succ s) (pairT (pairT s b) Y)

ipra_subst frequencyIndex [subst_traceMinimum,subst_pairT]

theorem frequency_witness (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] prime (succ s)) (hb : Γ ⊢[PRAAx] lt b (succ s))
    (nz : Γ ⊢[PRAAx] nonzero (rationalTrace (entry Y b) s)) :
    let m := succ s
    let i := frequencyIndex p s b Y
    let t := unitWeight (rationalTrace
      (FiniteAlgebra.phaseVector m (inversePhase m b i) (phaseTransform m Y i)) s) m
    Γ ⊢[PRAAx] lt i m ⋏ nonzero t ⋏ zle (value p t) (value p (rationalTrace (entry Y b) s)) := by
  intro m i t
  have h := trace_witness inverseTransformBody s m (pairT (pairT s b) Y) m hp nz
    (phase_inversion s b Y hq hb).eqSymm
  exact witness_congr hp h (multiply_congr (rational_trace_congr s
    (inverse_transform_term s b Y i)) (.eqRefl (inverseNat m)))

/-- Read the chosen sample directly on the input words when the
cyclotomic coefficients agree modulo the all-ones vector. -/
theorem cyclotomic_witness (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] prime (succ s)) (hb : Γ ⊢[PRAAx] lt b (succ s))
    (nz : Γ ⊢[PRAAx] nonzero (rationalTrace (entry Y b) s))
    (h : Γ ⊢[PRAAx] cyclotomicReads (succ s) N V Y u) :
    let m := succ s
    let i := frequencyIndex p s b Y
    let t := unitWeight (rationalTrace
      (phaseSample m N (entry (inversePhases m b) i) (entry V i) u) s) m
    Γ ⊢[PRAAx] lt i m ⋏ nonzero t ⋏ zle (value p t) (value p (rationalTrace (entry Y b) s)) := by
  intro m i t
  have a := trace_witness inverseTransformBody s m (pairT (pairT s b) Y) m hp nz
    (phase_inversion s b Y hq hb).eqSymm
  have e := inverse_sample_trace s N b V Y u i a.andE₁ h
  have ex := e.eqTrans (rational_trace_congr s (phase_sample_at m N (inversePhases m b) V u i))
  exact witness_congr hp a (multiply_congr ex (.eqRefl (inverseNat m)))

#print axioms trace_witness
#print axioms frequency_witness
#print axioms cyclotomic_witness

end LeanProofs.IPRA.Algebra.FiniteSeries

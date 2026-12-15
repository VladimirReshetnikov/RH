import IPRADerivations.Algebra.FiniteSeries.RationalPhaseWords
import IPRADerivations.Algebra.FiniteSeries.RationalWordReadVector

/-! # Word coefficients of a family with independent cyclic phases

The family carries a matrix of vector coefficients for each sample
and a list of natural exponents. Reduce each exponent modulo the
number of coordinates. The sample program reads unshifted data
and applies a single phase to the resulting vector. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open FiniteAlgebra (phaseVector subst_phaseVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseData (m N K V : PTm n) := pairT (pairT m N) (pairT K V)
ipra_subst phaseData

private def phaseBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  phaseRows (fstT a) (sndT a) (rem (entry (fstT b) (var 0)) (fstT a)) (entry (sndT b) (var 0))

def phaseFamily (m N K V T : PTm n) := sequence phaseBody T (phaseData m N K V)
ipra_subst phaseFamily [subst_sequence,subst_phaseData]

theorem phase_family_at (m N K V T i : PTm n) (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] entry (phaseFamily m N K V T) i ≐ phaseRows m N (rem (entry K i) m) (entry V i) := by
  refine (sequence_decode phaseBody hi).eqTrans ?_
  ipra_eval [phaseBody,phaseData,subst_phaseRows,rem,subst_ap2,subst_entry]

theorem integral_phase_family (p m N K V T : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralMatrices p V T N m) :
    Γ ⊢[PRAAx] integralMatrices p (phaseFamily m N K V T) T m N := by
  unfold integralMatrices
  ipra_enter [hi] with [hp] using [subst_prime,subst_integralRows,subst_entry,subst_phaseFamily]
  ipra_rw [phase_family_at _ _ _ _ _ _ hi] using [subst_integralRows]
  exact integral_phase_rows _ _ _ _ _ hp (h.allOpen.wk.impE hi)

def phaseSample (m N k Y u : PTm n) :=
  phaseVector m (rem k m) (wordReadVector m (phaseRows m N zero Y) u)
ipra_subst phaseSample [subst_phaseVector,subst_wordReadVector,subst_phaseRows,rem,subst_ap2]

def phaseSamples : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  phaseSample (fstT a) (sndT a) (entry (fstT b) (var 0)) (entry (sndT b) (var 0)) (sndT (var 1))

theorem phase_sample_at (m N K V u i : PTm n) :
    Γ ⊢[PRAAx] inst2 phaseSamples i (pairT (phaseData m N K V) u) ≐
      phaseSample m N (entry K i) (entry V i) u := by
  have h := fst_pair (Γ := Γ) (pairT (pairT m N) (pairT K V)) u
  ipra_congr (phaseSample (var 0) (var 1) (entry (var 2) (var 3)) (entry (var 4) (var 3))
      (var 5) : PTm 6)
    with [h.fstE.fstE,h.fstE.sndE,h.sndE.fstE,.eqRefl i,h.sndE.sndE,snd_pair _ u]
    using [inst2,phaseSamples,phaseData,subst_phaseSample,subst_entry]

theorem phase_sample_read (s d L N k Y B r e t c : PTm n) :
    Γ ⊢[PRAAx] coordinateWordReads s d L (phaseRows (succ s) N (rem k (succ s)) Y) B r e t c
      (phaseSample (succ s) N k Y (readParams d L B r e t c)) :=
  phase_word_reads _ _ _ _ _ _ _ _ _ _ _ _ (Combinatorics.LegendreDigits.dm
    (Common.pos_of_one_le (Common.one_le_succ s)) k).andE₂ (word_read_vector _ _ _ _ _ _ _ _ _)

theorem phase_sample_terms (s d L N K V T B r e t c : PTm n) :
    Γ ⊢[PRAAx] matrixWordTerms phaseSamples s d L (phaseFamily (succ s) N K V T) T B r e t c
      (pairT (phaseData (succ s) N K V) (readParams d L B r e t c)) := by
  unfold matrixWordTerms
  ipra_enter [hi] using [subst_coordinateWordReads,subst_entry,subst_phaseFamily,subst_inst2,
    subst_pairT,subst_phaseData,subst_readParams]
  ipra_rw [phase_family_at _ _ _ _ _ _ hi,phase_sample_at] using [subst_coordinateWordReads]
  exact phase_sample_read _ _ _ _ _ _ _ _ _ _ _

#print axioms integral_phase_family
#print axioms phase_sample_terms

end LeanProofs.IPRA.Algebra.FiniteSeries

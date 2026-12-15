import IPRADerivations.Algebra.FiniteSeries.RationalCyclotomicTrace
import IPRADerivations.Algebra.FiniteSeries.RationalFourierPrefactor

/-! # Recover a trace from cyclic word reads modulo the all-ones vector

The offset may vary with frequency, word and degree. Its value is
computed from the two constant coordinates before any phase shift. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open FiniteAlgebra (subst_phaseVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalNaturalFractions (unitWeight)
open RationalAlgebra (multiply_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cyclotomicReads (m N V Y u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    constantDifference (Syn.shift m) (phaseTransform (Syn.shift m) (Syn.shift Y) (var 0))
      (wordReadVector (Syn.shift m)
        (phaseRows (Syn.shift m) (Syn.shift N) zero (entry (Syn.shift V) (var 0))) (Syn.shift u)))
ipra_subst cyclotomicReads [subst_constantDifference,subst_phaseTransform,subst_wordReadVector,
  subst_phaseRows,subst_entry,Syn.subst_shift,Syn.shift_subst]

private theorem trace_congr {A B : PTm n} (s : PTm n) (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] rationalTrace A s ≐ rationalTrace B s := by
  ipra_rw [e] using [subst_rationalTrace]

private theorem rotate_congr {k l : PTm n} (m Z : PTm n) (e : Γ ⊢[PRAAx] k ≐ l) :
    Γ ⊢[PRAAx] FiniteAlgebra.phaseVector m k Z ≐ FiniteAlgebra.phaseVector m l Z := by
  ipra_rw [e] using [subst_phaseVector]

theorem inverse_sample_trace (s N b V Y u i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (succ s)) (h : Γ ⊢[PRAAx] cyclotomicReads (succ s) N V Y u) :
    let m := succ s
    Γ ⊢[PRAAx] rationalTrace (inst2 inverseTransformBody i (pairT (pairT s b) Y)) s ≐
      rationalTrace (inst2 phaseSamples i (pairT (phaseData m N (inversePhases m b) V) u)) s := by
  intro m
  have pos := Common.pos_of_one_le (Γ := Γ) (Common.one_le_succ s)
  have bound := (Combinatorics.LegendreDigits.dm pos (monus m b * i)).andE₂
  have phase := (congrAp2 remF (inverse_phases_at m b i hi) (.eqRefl m)).eqTrans
    (Division.rem_idempotent pos)
  refine (trace_congr s (inverse_transform_term s b Y i)).eqTrans
    (Prf.eqTrans ?_ (trace_congr s (phase_sample_at m N (inversePhases m b) V u i)).eqSymm)
  let Z := wordReadVector m (phaseRows m N zero (entry V i)) u
  refine Prf.eqTrans ?_ (trace_congr s (rotate_congr m Z phase)).eqSymm
  apply phase_trace_of_constant_difference s (phaseTransform m Y i) Z (inversePhase m b i) bound
  unfold cyclotomicReads at h
  ipra_elim h at i with [hi] using [subst_constantDifference,subst_phaseTransform,
    subst_wordReadVector,subst_phaseRows,subst_entry]

theorem cyclotomic_inversion (s N b V Y u : PTm n)
    (hp : Γ ⊢[PRAAx] prime (succ s)) (hb : Γ ⊢[PRAAx] lt b (succ s))
    (h : Γ ⊢[PRAAx] cyclotomicReads (succ s) N V Y u) :
    let m := succ s
    Γ ⊢[PRAAx] rationalTrace (entry Y b) s ≐ phaseAverage s N (inversePhases m b) V m m u := by
  intro m
  refine (phase_inversion s b Y hp hb).eqSymm.eqTrans (multiply_congr ?_ (.eqRefl _))
  refine (rational_trace_sum _ _ _ _).eqTrans (Prf.eqTrans ?_ (rational_trace_sum _ _ _ _).eqSymm)
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_pairT,subst_phaseData,subst_inversePhases,subst_cyclotomicReads]
  refine (sample_trace_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (sample_trace_at _ _ _ _).eqSymm)
  exact inverse_sample_trace _ _ _ _ _ _ _ hi h

theorem cyclotomic_prefactor_read (s d L b V B r e t c Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime (succ s)) (hb : Γ ⊢[PRAAx] lt b (succ s))
    (w : Γ ⊢[PRAAx] word d L e t) (ht : Γ ⊢[PRAAx] le t d)
    (h : Γ ⊢[PRAAx] cyclotomicReads (succ s) (wordBlock d L) V Y (readParams d L B r e t c)) :
    Γ ⊢[PRAAx] rationalTrace (entry Y b) s ≐
      unitWeight (wordPowerRead d L (rationalWordTable d L
        (fourierPrefactor s (wordBlock d L) b V)) B r e t) c :=
  (cyclotomic_inversion _ _ _ _ _ _ hp hb h).eqTrans (phase_average_word _ _ _ _ _ _ _ _ _ _ _ _ w ht)

#print axioms inverse_sample_trace
#print axioms cyclotomic_inversion
#print axioms cyclotomic_prefactor_read

end LeanProofs.IPRA.Algebra.FiniteSeries

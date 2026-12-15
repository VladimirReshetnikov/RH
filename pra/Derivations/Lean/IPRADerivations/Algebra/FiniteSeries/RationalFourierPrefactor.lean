import IPRADerivations.Algebra.FiniteSeries.RationalPhaseInversion
import IPRADerivations.Algebra.FiniteSeries.RationalPhaseAverage

/-! # Recover a common scalar prefactor from Fourier data

Each frequency has its own vector prefactor. All frequencies share
the right factor and its power. Fourier inversion gives a single
prefactor for the trace at any selected input index, independent of
the coefficient address. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalNaturalFractions (unitWeight)
open RationalAlgebra (multiply_congr)
open RationalDeterminantPrimeIntegral (integral_normalize)
open RationalPolynomialPrimeIntegral (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inversePhases (m b : PTm n) :=
  sequence (inversePhase (fstT (var 1)) (sndT (var 1)) (var 0)) m (pairT m b)
ipra_subst inversePhases [subst_sequence]

theorem inverse_phases_at (m b i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (inversePhases m b) i ≐ inversePhase m b i := by
  refine (sequence_decode _ hi).eqTrans ?_
  ipra_eval [subst_inversePhase]

def fourierPrefactor (s N b V : PTm n) :=
  phasePrefactor s N (inversePhases (succ s) b) V (succ s) (succ s)
ipra_subst fourierPrefactor [subst_phasePrefactor,subst_inversePhases]

theorem integral_fourier_prefactor (p s N b V : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] le one s) (unit : Γ ⊢[PRAAx] neg (dvd p s))
    (period : Γ ⊢[PRAAx] neg (dvd p (succ s)))
    (hv : Γ ⊢[PRAAx] integralMatrices p V (succ s) N (succ s)) :
    Γ ⊢[PRAAx] coefficients p (fourierPrefactor s N b V) N :=
  integral_phase_prefactor _ _ _ _ _ _ _ hp hs unit
    (integral_normalize _ _ _ hp (Common.one_le_succ s) period) hv

def fourierWordReads (s d L V B r e t c Y : PTm n) :=
  let m := succ s
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    coordinateWordReads (Syn.shift s) (Syn.shift d) (Syn.shift L)
      (phaseRows (Syn.shift m) (wordBlock (Syn.shift d) (Syn.shift L)) zero (entry (Syn.shift V) (var 0)))
      (Syn.shift B) (Syn.shift r) (Syn.shift e) (Syn.shift t) (Syn.shift c)
      (phaseTransform (Syn.shift m) (Syn.shift Y) (var 0)))
ipra_subst fourierWordReads [subst_coordinateWordReads,subst_phaseTransform,subst_phaseRows,
  subst_entry,subst_wordBlock,Syn.subst_shift,Syn.shift_subst]

private theorem inverse_rows_at (s N b V i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ s)) :
    let m := succ s
    Γ ⊢[PRAAx] entry (phaseFamily m N (inversePhases m b) V m) i ≐
      phaseRows m N (inversePhase m b i) (entry V i) := by
  intro m
  refine (phase_family_at _ _ _ _ _ _ hi).eqTrans ?_
  have pos := Common.pos_of_one_le (Γ := Γ) (Common.one_le_succ s)
  have h := (congrAp2 remF (inverse_phases_at m b i hi) (.eqRefl m)).eqTrans
    (Division.rem_idempotent pos)
  ipra_rw [h] using [subst_phaseRows]

theorem inverse_matrix_terms (s d L b V B r e t c Y : PTm n)
    (h : Γ ⊢[PRAAx] fourierWordReads s d L V B r e t c Y) :
    let m := succ s
    Γ ⊢[PRAAx] matrixWordTerms inverseTransformBody s d L
      (phaseFamily m (wordBlock d L) (inversePhases m b) V m) m B r e t c (pairT (pairT s b) Y) := by
  dsimp only [matrixWordTerms]
  ipra_enter [hi] using [subst_coordinateWordReads,subst_entry,subst_phaseFamily,subst_inversePhases,
    subst_wordBlock,subst_inst2,subst_pairT]
  ipra_scope i sh Δ shifting [s,b]
  have bound := Combinatorics.LegendreDigits.dm (Γ := Δ) (Common.pos_of_one_le
    (Common.one_le_succ s')) (monus (succ s') b' * i)
  ipra_rw [inverse_rows_at _ _ _ _ _ hi,inverse_transform_term] using [subst_coordinateWordReads]
  have read := h.allOpen.wk.impE hi
  simp only [Syn.shift,PTm.subst_succ] at read
  exact phase_word_reads _ _ _ _ _ _ _ _ _ _ _ _ bound.andE₂ read

theorem fourier_prefactor_read (s d L b V B r e t c Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime (succ s)) (hb : Γ ⊢[PRAAx] lt b (succ s))
    (w : Γ ⊢[PRAAx] word d L e t) (ht : Γ ⊢[PRAAx] le t d)
    (h : Γ ⊢[PRAAx] fourierWordReads s d L V B r e t c Y) :
    Γ ⊢[PRAAx] rationalTrace (entry Y b) s ≐
      unitWeight (wordPowerRead d L (rationalWordTable d L
        (fourierPrefactor s (wordBlock d L) b V)) B r e t) c := by
  have terms := matrix_trace_terms inverseTransformBody s d L _ _ B r e t c _ w ht
    (inverse_matrix_terms _ _ _ b _ _ _ _ _ _ _ h)
  exact (phase_inversion s b Y hp hb).eqSymm.eqTrans
    ((multiply_congr (rational_trace_sum _ _ _ _) (.eqRefl _)).eqTrans
      (averaged_word_sum traceFamily (sampleTrace inverseTransformBody) _ _ _ _ _ _ _ _ _ _ _ _ w ht terms))

#print axioms integral_fourier_prefactor
#print axioms fourier_prefactor_read

end LeanProofs.IPRA.Algebra.FiniteSeries

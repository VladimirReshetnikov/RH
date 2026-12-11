import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedStoredPoisson
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAbelSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredSubstitution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalDetectorClock
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder

/-! Assemble the retained compact Poisson comparison on the original
chart. The detector precision can be chosen before the character or
its conductor, and the stored clocks already pay both changes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedCompactSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRootScheduleOrder (binary_length_mono)
open GeneratedExponentTables (count)
open TwistThetaCharacterAmplitudes (characterBody)
open TwistThetaCoefficientPhaseTransfer (subst_data)
open TwistThetaCompactPoissonTruncation (subst_coefficientCutoff)
open TwistThetaDetectorGrid (meshFactor)
open TwistThetaLeftMellinFineCells (thetaRadius)
open TwistThetaOrdinaryAbelSchedule (head_chart_guards)
open TwistThetaOrdinaryObservationStability (cutoff clock subst_cutoff subst_clock)
open TwistThetaOrdinaryPointwisePoisson (reserve subst_reserve)
open TwistThetaOrdinaryPoissonClock (scheduled_clock_paid)
open TwistThetaOrdinaryStoredSubstitution (substSchedule subst_uniform)
open TwistThetaOrdinaryUniformRight (uniformSchedule)
open TwistThetaPanelSchedule (precision precision_paid)
open TwistThetaPrimitiveCatalogueEntries (subst_thetaParity)
open TwistThetaReciprocalDetectorClock (normClock)
open TwistThetaReciprocalOriginalMajorants (poissonRows subst_poissonRows)
open TwistThetaRetainedCompactStability (cost radius budget)
open TwistThetaRetainedObservationStability (phaseBits subst_phaseBits)
open TwistThetaRetainedPointwisePoisson (denominator subst_denominator)
open TwistThetaRetainedPoissonInterval (interval subst_interval poisson_rows)
open TwistThetaRetainedPrimitiveData (data thetaParity)
open TwistThetaRetainedStoredPoisson (stored_rows)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def detectorBits (T : PTm n) : PTm n := phaseBits (num 16*(T*T)) (two*reserve T (two*num 64))
ipra_subst detectorBits [subst_phaseBits, subst_reserve, two]

private theorem phase_mono {M N E : PTm n} (leMN : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] le (phaseBits M E) (phaseBits N E) := by
  have amp := mul_le_mul_right TwistThetaCoefficientPhaseTransfer.rowError (mul_le_mul_left two (sq_le_sq leMN))
  have scale := mul_le_mul_left (num 3) leMN
  have pair := Common.add_le_add scale (add_le_add_left one scale)
  exact binary_length_mono (Common.add_le_add amp
    (mul_le_mul_right E (mul_le_mul_left (num 16) (Common.mul_le_mul pair amp))))

/-- The reciprocal detector's own clock floor pays the return from the
later Gaussian observation, even at the largest reflected time. -/
theorem reflected_paid (S T H p : PTm n)
    (large : Γ ⊢[PRAAx] le (num 128) T)
    (paid : Γ ⊢[PRAAx] le (precision S (normClock T H)) p) :
    Γ ⊢[PRAAx] le (cost (num 16) S T H) (unit p) := by
  have bulk : Γ ⊢[PRAAx] le (num 3072) (T*T) := le_trans (by ipra_le!) (sq_le_sq large)
  have grow := mul_le_mul_left (num 256*(S*S)*((T*T)*(T*T))*(H*H)) bulk
  exact le_trans (by ipra_le! with [grow] using [cost, radius, budget, normClock, thetaRadius, precision])
    (precision_paid S _ p paid)

/-- Extend both cutoffs first and take common clock floors at those
lengths. The actual computations can extend each of them again. -/
def cofinal (Q o s d P V T z N S p q : PTm n) : Fm PTm n :=
  let M := num 16*P
  let H := two*num 64
  let E := two*reserve T H
  let X := N+cutoff M E
  let Y := S+cutoff P E
  interval Q o s d P V (denominator P T H) z X Y (p+clock M E X) (q+clock P E Y)

ipra_subst cofinal [subst_interval, subst_denominator, subst_reserve, subst_cutoff, subst_clock, two]

def comparison (Q o s d P T z Y C p : PTm n) : Fm PTm n :=
  let J := uniformSchedule T z Y C
  cofinal Q o s d P J.timeDenominator T z J.columns (coefficientCutoff T) J.rowClock p

@[simp] theorem subst_comparison {m : ℕ} (σ : Fin n → PTm m) (Q o s d P T z Y C p : PTm n) :
    Fm.subst (comparison Q o s d P T z Y C p) σ =
      comparison (Syn.subst σ Q) (Syn.subst σ o) (Syn.subst σ s) (Syn.subst σ d) (Syn.subst σ P)
        (Syn.subst σ T) (Syn.subst σ z) (Syn.subst σ Y) (Syn.subst σ C) (Syn.subst σ p) := by
  have chart := subst_uniform σ T z Y C
  simp [comparison, ← chart, substSchedule]

def stored (Q o s d P T z Y C p : PTm n) : Fm PTm n :=
  let J := uniformSchedule T z Y C
  let V := J.timeDenominator
  let A := quo V (num 16*P)
  let S := coefficientCutoff T
  let I := pred (meshFactor T S*J.detectorRefinement)
  let a := data Q o s
  poissonRows characterBody characterBody P V A (monus I A) J.columns S d (thetaParity Q o)
    J.rowClock p a a z T (num 64)

@[simp] theorem subst_stored {m : ℕ} (σ : Fin n → PTm m) (Q o s d P T z Y C p : PTm n) :
    Fm.subst (stored Q o s d P T z Y C p) σ =
      stored (Syn.subst σ Q) (Syn.subst σ o) (Syn.subst σ s) (Syn.subst σ d) (Syn.subst σ P)
        (Syn.subst σ T) (Syn.subst σ z) (Syn.subst σ Y) (Syn.subst σ C) (Syn.subst σ p) := by
  have chart := subst_uniform σ T z Y C
  simp [stored, ← chart, substSchedule, subst_data, subst_thetaParity]

/-- Both endpoints here use the literal stored cutoff and clock. The
prime is supplied by its predecessor d to match the detector's address. -/
theorem stored_of_comparison (Q o s d P T z Y C p : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (large : Γ ⊢[PRAAx] le (num 128) T) (hP : Γ ⊢[PRAAx] le one P)
    (conductor : Γ ⊢[PRAAx] le P (T*T)) (detector : Γ ⊢[PRAAx] le (detectorBits T) s)
    (paid : Γ ⊢[PRAAx] le (precision (coefficientCutoff T) (normClock T (num 64))) p)
    (input : Γ ⊢[PRAAx] comparison Q o s (succ d) P T z Y C p) :
    Γ ⊢[PRAAx] stored Q o s d P T z Y C p := by
  let J := uniformSchedule T z Y C
  let V := J.timeDenominator
  let N := J.columns
  let S := coefficientCutoff T
  let A := quo V (num 16*P)
  let I := pred (meshFactor T S*J.detectorRefinement)
  let H : PTm n := num 64
  let M := num 16*P
  let E := two*reserve T (two*H)
  let L := cutoff M E
  let K := cutoff P E
  let r := J.rowClock+clock M E (N+L)
  let u := p+clock P E (S+K)
  have ht : Γ ⊢[PRAAx] le one T := le_trans (by ipra_le!) large
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos using [H]
  ipra_rcases head_chart_guards P T z Y C hP ht conductor as ⟨hV, _, _, _, short, hA, seam, _⟩
  have low : Γ ⊢[PRAAx] le (cost one N T H) (unit J.rowClock) :=
    le_congr (by unfold cost radius budget N; ipra_ring) (.eqRefl _)
      (scheduled_clock_paid T z Y C H ht (le_refl _))
  have high := reflected_paid S T H p large paid
  have bits : Γ ⊢[PRAAx] le (phaseBits M E) s :=
    le_trans (phase_mono (mul_le_mul_left (num 16) conductor)) detector
  have second : Γ ⊢[PRAAx] le (phaseBits P E) s := le_trans (phase_mono (by ipra_le! using [M])) bits
  have rows := (poisson_rows Q o s d P V T (two*H) z A I (N+L) (S+K) r u
    hQ ho hP hV ht (by ipra_pos with [hH]) hA short seam) (le_add_left _ _) (le_add_left _ _)
      (le_add_left _ _) (le_add_left _ _) bits second input
  exact (stored_rows Q o s d P V T H z A I N L S K J.rowClock p r u hQ ho large hH (le_refl _) hP hV
    conductor hA short seam (le_add_right _ _) (le_refl _) low high (le_add_right _ _) (le_add_right _ _)) rows

#print axioms reflected_paid
#print axioms stored_of_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedCompactSchedule

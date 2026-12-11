import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedPointwisePoisson
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryPoissonInterval
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrimitiveCatalogueEntries

/-! Specialize the complex retained-character comparison independently
at every reversed time address of the compact reciprocal chart. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedPoissonInterval

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRationalNormSquareTransport (value subst_value)
open GaussianRationalReciprocalLattice (timeIndex subst_timeIndex)
open GeneratedExponentTables (count subst_count)
open RationalGaussianEmbedding (embed subst_embed)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaCharacterAmplitudes (characterBody rawCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData subst_data subst_nativeData subst_phaseClock)
open TwistThetaOrdinaryObservationStability (cutoff clock subst_cutoff subst_clock)
open TwistThetaOrdinaryPointwisePoisson (reserve subst_reserve)
open TwistThetaOrdinaryPoissonInterval (time_guards)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum)
open TwistThetaPoissonGaussWeight (reflectedSample subst_reflectedSample)
open TwistThetaPrimitiveCatalogueEntries (subst_thetaParity)
open TwistThetaReciprocalOriginalMajorants (poissonAt poissonRows subst_poissonAt)
open TwistThetaRetainedObservationStability (phaseBits subst_phaseBits)
open TwistThetaRetainedPointwisePoisson (denominator subst_denominator restore_at)
open TwistThetaRetainedPrimitiveData (data thetaParity)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sample (Q o s₀ d P U V D z N S p q F K r u c s G : PTm n) : Fm PTm n :=
  let j := thetaParity Q o
  let X := thetaSum rawCharacterBody F d U V j r (nativeData Q o c s) z
  let Y := thetaSum rawCharacterBody K d V (P*U) j u (nativeData Q o c s) z
  le N F ⋏ le S K ⋏ le p r ⋏ le q u ⋏ le (phaseClock (succ s₀)) c ⋏
    distanceBounded X (reflectedSample G (point Y) P U V) one D ⋏
    distanceBounded (value G) (embed (fraction P one)) one D

ipra_subst sample [subst_thetaParity, subst_thetaSum, subst_nativeData, subst_reflectedSample, subst_phaseClock,
  subst_point, subst_value, subst_embed, subst_fraction, subst_distanceBounded, one]

/-- No uniform choice of native observations is required. -/
def atTime (Q o s₀ d P U V D z N S p q : PTm n) : Fm PTm n :=
  let sh (v : PTm n) := Syn.shift v
  let w : PTm (n+1) := var 0
  .ex (sample (sh Q) (sh o) (sh s₀) (sh d) (sh P) (sh U) (sh V) (sh D) (sh z)
    (sh N) (sh S) (sh p) (sh q)
    (fstT (fstT (fstT w))) (sndT (fstT (fstT w))) (fstT (sndT (fstT w))) (sndT (sndT (fstT w)))
    (fstT (fstT (sndT w))) (sndT (fstT (sndT w))) (sndT (sndT w)))

ipra_subst atTime [subst_sample, Syn.subst_shift, Syn.shift_subst]

theorem at_time_of_sample (Q o s₀ d P U V D z N S p q F K r u c s G : PTm n)
    (h : Γ ⊢[PRAAx] sample Q o s₀ d P U V D z N S p q F K r u c s G) :
    Γ ⊢[PRAAx] atTime Q o s₀ d P U V D z N S p q := by
  refine .exI (pairT (pairT (pairT F K) (pairT r u)) (pairT (pairT c s) G)) ?_
  simp only [subst_sample, Syn.subst_inst_shift, subst_fstT, subst_sndT, Syn.subst_var, Syn.inst_zero]
  ipra_transport h using [subst_sample] <;> ipra_pair_simp

def interval (Q o s₀ d P V D z N S p q : PTm n) : Fm PTm n :=
  let sh (v : PTm n) := Syn.shift v
  let U : PTm (n+1) := var 0
  .all (le one U ⟶ le U (sh V) ⟶ le (sh V) (num 16*(sh P*U)) ⟶
    atTime (sh Q) (sh o) (sh s₀) (sh d) (sh P) U (sh V) (sh D) (sh z) (sh N) (sh S) (sh p) (sh q))

ipra_subst interval [subst_atTime, Syn.subst_shift, Syn.shift_subst, one]

private theorem restore_time (Q o s₀ d P V T H z A L i N S p q : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V)
    (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H) :
    let U := timeIndex A L i
    let M := num 16*P
    let E := two*reserve T H
    let D := denominator P T H
    let x := data Q o s₀
    (Γ ⊢[PRAAx] le one U) → (Γ ⊢[PRAAx] le U V) → (Γ ⊢[PRAAx] le V (num 16*(P*U))) →
    (Γ ⊢[PRAAx] le (cutoff M E) N) → (Γ ⊢[PRAAx] le (cutoff P E) S) →
    (Γ ⊢[PRAAx] le (clock M E N) p) → (Γ ⊢[PRAAx] le (clock P E S) q) →
    (Γ ⊢[PRAAx] le (phaseBits M E) s₀) → (Γ ⊢[PRAAx] le (phaseBits P E) s₀) →
    (Γ ⊢[PRAAx] atTime Q o s₀ (succ d) P U V D z N S p q) →
    (Γ ⊢[PRAAx] poissonAt characterBody characterBody P V A L N S d (thetaParity Q o) p q x x z T H i) := by
  intro U M E D x hU time back low high hp hq bits₁ bits₂ atU
  unfold atTime at atU
  ipra_obtain raw := atU with [hQ, ho, hP, hV, hT, hH, hU, time, back, low, high, hp, hq, bits₁, bits₂]
    using [U, M, E, D, x, subst_count, subst_poissonAt, subst_timeIndex, subst_data, subst_thetaParity,
      subst_cutoff, subst_clock, subst_reserve, subst_phaseBits, subst_denominator]
  ipra_scope w sh Δ shifting [Q, o, s₀, d, P, V, T, H, z, A, L, i, N, S, p, q]
  unfold sample at raw
  ipra_rcases raw as ⟨hF, hK, hr, hu, late, close, gauss⟩
  exact (restore_at Q' o' (fstT (fstT (sndT w))) (sndT (fstT (sndT w))) s₀' (succ d') P'
    (timeIndex A' L' i') V' T' H' z' N' S' p' q' (fstT (fstT (fstT w))) (sndT (fstT (fstT w)))
    (fstT (sndT (fstT w))) (sndT (sndT (fstT w))) (sndT (sndT w)) hQ ho hP hU hV hT hH time back)
    low high hp hq bits₁ bits₂ hF hK hr hu late close gauss

/-- The existential is opened only after specializing the time address. -/
theorem poisson_rows (Q o s₀ d P V T H z A I N S p q : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V)
    (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (hA : Γ ⊢[PRAAx] le one A) (short : Γ ⊢[PRAAx] le I V) (seam : Γ ⊢[PRAAx] num 16*(P*A) ≐ V) :
    let M := num 16*P
    let E := two*reserve T H
    let D := denominator P T H
    let x := data Q o s₀
    (Γ ⊢[PRAAx] le (cutoff M E) N) → (Γ ⊢[PRAAx] le (cutoff P E) S) →
    (Γ ⊢[PRAAx] le (clock M E N) p) → (Γ ⊢[PRAAx] le (clock P E S) q) →
    (Γ ⊢[PRAAx] le (phaseBits M E) s₀) → (Γ ⊢[PRAAx] le (phaseBits P E) s₀) →
    (Γ ⊢[PRAAx] interval Q o s₀ (succ d) P V D z N S p q) →
    (Γ ⊢[PRAAx] poissonRows characterBody characterBody P V A (monus I A) N S d
      (thetaParity Q o) p q x x z T H) := by
  intro M E D x low high hp hq bits₁ bits₂ allTimes
  unfold poissonRows
  ipra_enter [hi] with [hQ, ho, hP, hV, hT, hH, hA, short, seam, low, high, hp, hq, bits₁, bits₂, allTimes]
    using [M, E, D, x, subst_count, subst_data, subst_thetaParity, subst_cutoff, subst_clock, subst_reserve,
      subst_phaseBits, subst_interval, subst_denominator]
  ipra_scope i sh Δ shifting [Q, o, s₀, d, P, V, T, H, z, A, I, N, S, p, q]
  let U := timeIndex A' (monus I' A') i
  ipra_rcases time_guards P' V' A' I' i hA short seam hi as ⟨hU, time, back⟩
  unfold interval at allTimes
  ipra_specialize allTimes at U as atU with [hU, time, back] using [subst_atTime]
  exact (restore_time Q' o' s₀' d' P' V' T' H' z' A' (monus I' A') i N' S' p' q' hQ ho hP hV hT hH)
    hU time back low high hp hq bits₁ bits₂ atU

#print axioms at_time_of_sample
#print axioms poisson_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedPoissonInterval

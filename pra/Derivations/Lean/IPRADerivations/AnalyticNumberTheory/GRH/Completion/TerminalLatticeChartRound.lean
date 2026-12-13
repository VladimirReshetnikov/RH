import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartRefinement

/-! Construct the whole signed table by nearest-integer sampling.
Each moment may be identified independently with some integer at
the requested accuracy. No program for those witnesses is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalSupMetric (numeratorOf)
open TerminalNewtonPrefix (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalDistanceOrder
  (distance_congr distance_symmetric distance_radius_mono_den norm_from_distance_same)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSeparatedDeflation (separation separationFrom separated_at)
open TerminalGeneratorGap (divisor transport)
open TerminalGeneratorHankel (images)
open TerminalTraceGenerator (pure pure_at)
open TerminalTraceClock (comparison)
open TerminalGeneratorSchedule (traces)
open RationalIntegerNormalization (normalize integerCode normalize_integer integerCode_congr)
open RationalGaussianEmbedding (embed embed_congr)
open TerminalTraceRounding (nearest quarter)
open TerminalTraceSamples (total samples at_sample)
open TerminalTraceRecovery (trace signed)

def nearInteger (z D : PTm n) := Fm.ex (distanceBounded (Syn.shift z)
  (embed (normalize ⟨fstT (var 0),sndT (var 0)⟩ one)) one (Syn.shift D))

def integerMoments (B m N D : PTm n) := Fm.all (le (var 0) (Syn.shift N) ⟶
  nearInteger (total (pure (Syn.shift B) (Syn.shift m)) (Syn.shift m) (var 0)) (Syn.shift D))

def roundedTable (B m N : PTm n) := TerminalTraceSamples.samples (pure B m) m (succ N)

ipra_subst nearInteger [Syn.subst_shift,Syn.shift_subst,ZT.subst]
ipra_subst integerMoments [Syn.subst_shift,Syn.shift_subst]
ipra_subst roundedTable

theorem round_at (z D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le (num 4) D)
    (h : Γ ⊢[PRAAx] distanceBounded z (embed (normalize a one)) one D) :
    Γ ⊢[PRAAx] distanceBounded z (embed (integerCode (nearest z))) one D := by
  have e := quarter z a (distance_radius_mono_den (by ipra_pos) hD h)
  have u := normalize_integer (Γ := Γ) a a one (le_refl one)
    (ZT.derive (by simp only [ZT.toZ_mul,ZT.toZ_ofNat]; ipra_simps; ring))
  exact distance_congr (.eqRefl _) (embed_congr (u.eqTrans (integerCode_congr e).eqSymm))
    (.eqRefl _) (.eqRefl _) h

theorem round_integer (z D : PTm n) (hD : Γ ⊢[PRAAx] le (num 4) D)
    (h : Γ ⊢[PRAAx] nearInteger z D) :
    Γ ⊢[PRAAx] distanceBounded z (embed (integerCode (nearest z))) one D := by
  unfold nearInteger at h
  ipra_obtain a := h with [hD]
  exact round_at _ _ ⟨fstT (var 0),sndT (var 0)⟩ hD a

theorem rounded_tracks (B m N D : PTm n) (hD : Γ ⊢[PRAAx] le (num 4) D)
    (h : Γ ⊢[PRAAx] integerMoments B m N D) :
    Γ ⊢[PRAAx] tracks B (roundedTable B m N) m N D := by
  unfold tracks
  ipra_enter [hi] with [hD,h]
  ipra_scope i sh Δ shifting [B,m,N]
  ipra_specialize h at i as e with [hi] using [integerMoments]
  have u := TerminalTraceSamples.at_sample (pure B' m') m' (succ N') i (Order.succ_le_succ hi)
  exact distance_congr (.eqRefl _) (embed_congr (integerCode_congr u).eqSymm)
    (.eqRefl _) (.eqRefl _) (round_integer _ _ hD e)

theorem rounded_refinement (A B m H Q D : PTm n)
    (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hl : Γ ⊢[PRAAx] labels A B m (resolution m H Q))
    (hd : Γ ⊢[PRAAx] le (request A m H Q) D)
    (h : Γ ⊢[PRAAx] integerMoments B m (horizon (coarse A m) m) D) :
    Γ ⊢[PRAAx] refinement A B (roundedTable B m (horizon (coarse A m) m)) m H Q D := by
  have h8 : Γ ⊢[PRAAx] le (num 8) D := le_trans (le_add_right _ _) hd
  exact .andI hb (.andI hl (.andI hd (rounded_tracks _ _ _ _ (le_trans (by ipra_le 4) h8) h)))

#print axioms round_integer
#print axioms rounded_tracks
#print axioms rounded_refinement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartRefinement

/-! Construct the whole signed table by nearest-integer sampling.
Each moment may be identified independently with some integer at
the requested accuracy. No program for those witnesses is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

export LeanProofs.IPRA.Analysis.GaussianScaledProximity
  (scaled subst_scaled cancel from_signed from_integer)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}


open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalDistanceOrder (distance_congr)
open TerminalTraceGenerator (pure)
open RationalIntegerNormalization (integerCode_congr)
open RationalGaussianEmbedding (embed_congr)
open TerminalTraceRounding (nearest)
open TerminalTraceSamples (total)
open TerminalTraceRecovery (signed)

export LeanProofs.IPRA.Analysis.GaussianRationalNearestInteger (nearInteger subst_nearInteger round_at round_integer)

def integerMoments (B m N D : PTm n) := Fm.all (le (var 0) (Syn.shift N) ⟶
  nearInteger (total (pure (Syn.shift B) (Syn.shift m)) (Syn.shift m) (var 0)) (Syn.shift D))

def roundedTable (B m N : PTm n) := TerminalTraceSamples.samples (pure B m) m (succ N)

ipra_subst integerMoments [Syn.subst_shift,Syn.shift_subst]
ipra_subst roundedTable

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

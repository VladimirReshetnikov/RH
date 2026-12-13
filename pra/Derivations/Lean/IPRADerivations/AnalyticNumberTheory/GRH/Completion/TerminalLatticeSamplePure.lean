import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSource

/-! The same labelled roots meet the generator schedule at any
specified denominator. Its rounded powers agree with the
integer companion traces through the final stored entry. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open RationalGaussianEmbedding (embed embed_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul)
open TerminalLatticeCyclic (moments scale packet subst_moments subst_scale subst_packet)
open TerminalTraceRecovery (vector subst_vector signed)
open TerminalLatticeSource (integers subst_integers radius radius_one observed observed_data
  observed_tracks traceCost subst_traceCost subst_observed)
open TerminalLatticeCyclic (normalized labelled_recovery)
open TerminalTraceGenerator (labels relation element)
open TerminalTraceClock (comparison)
open TerminalLatticeSource (track_at observed_model gap gap_positive)
open TerminalLatticeCyclic (initial_at exact_moments)
open TerminalGeneratorHankel (close)
open TerminalGeneratorGap (divisor)
open TerminalGeneratorSchedule (traces)
open TerminalTraceGenerator (pure powers)
open TerminalTraceRecovery (trace)
open TerminalTraceSamples (total)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem close_at (F m u D i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le (traceCost F m D) u)
    (hi : Γ ⊢[PRAAx] lt i (m+m)) :
    let A := observed F m u
    Γ ⊢[PRAAx] distanceBounded (total (pure A m) m i) (embed (trace (powers A m) i)) one D := by
  have a := (observed_model F m u hm int rank).andE₂
  have e := (initial_at _ _ _ _ _ (exact_moments _ _ int) hi).eqTrans (initial_at _ _ _ _ _ a hi).eqSymm
  have p := Common.pos_of_one_le (le_trans hm (le_add_right m m))
  have b : Γ ⊢[PRAAx] le i (pred (m+m)) := by ipra_le sl hi with natEq p
  exact distance_congr (.eqRefl _) e (.eqRefl _) (.eqRefl _) (track_at _ _ _ _ _ hm int rank hd hu b)

theorem generator (F m D u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le (traceCost F m D) u) :
    Γ ⊢[PRAAx] traces (observed F m u) m (radius F m) (divisor (gap F m)) D := by
  have a := observed_data F m u hm rank
  refine .andI a.andE₁ (.andI (radius_one _ _) (.andI (TerminalGeneratorGap.positive _ (gap_positive _ _))
    (.andI a.andE₂.andE₁ (.andI a.andE₂.andE₂.andE₁ ?_))))
  unfold close
  ipra_enter [hi] with [hm,int,rank,hd,hu] using [subst_integers,TerminalEulerRank.subst_test,
    subst_traceCost,subst_observed]
  exact close_at _ _ _ _ _ hm int rank hd hu hi

#print axioms close_at
#print axioms generator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

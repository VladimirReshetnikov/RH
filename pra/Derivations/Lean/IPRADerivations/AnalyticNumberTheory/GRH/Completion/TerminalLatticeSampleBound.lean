import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleCoordinates

/-! Control the actual label pairs used by trace rounding. The
Horner norm bound uses the source radius, so it is independent
of how late the root samples were taken. -/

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
open TerminalCrossScalar (rows subst_rows)
open TerminalLatticeMixed (coordinates coordinate_at subst_coordinates value_bound cap subst_cap)
open TerminalTraceGenerator (labels label_at subst_labels)
open TerminalTraceSamples (total term body_at near close subst_close)
open TerminalTraceClock (comparison denominator)
open TerminalGeneratorHankel (images subst_images)
open TerminalLatticeChart (tracks subst_tracks)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalDistanceOrder (distance_radius_mono_same)
open GaussianRationalReciprocal (bound_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def size (H m D R : PTm n) := cap (multiplier D) (rows H m) m R
ipra_subst size

theorem near_pair (u R S E : PTm n) (he : Γ ⊢[PRAAx] le one E)
    (x : Γ ⊢[PRAAx] bounded (fstT u) R one) (y : Γ ⊢[PRAAx] bounded (sndT u) S one) :
    Γ ⊢[PRAAx] near u u R S E :=
  .andI x (.andI x (.andI y (.andI
    (distance_radius_mono_same he (zero_le _) (distance_refl_zero _ _ he))
    (distance_radius_mono_same he (zero_le _) (distance_refl_zero _ _ he)))))

theorem close_labels (B H m D R E : PTm n) (he : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] images B m R) :
    let L := labels B (input B H m D) m
    Γ ⊢[PRAAx] close L L m R (size H m D R) E := by
  unfold close
  ipra_enter [hi] with [he,h] using [subst_images,subst_labels,subst_input,subst_size]
  ipra_scope i sh Δ shifting [B,H,m,D]
  ipra_specialize h at i as x with [hi] using [images]
  have e := label_at B' (input B' H' m' D') m' i hi
  refine near_pair _ _ _ _ he (bound_congr e.fstE.eqSymm (.eqRefl _) (.eqRefl _) x) ?_
  have a := e.sndE.eqTrans (entry_congr (snd_pair _ _) (.eqRefl i))
  exact bound_congr (a.eqTrans (coordinate_at _ _ _ _ _ hi)).eqSymm (.eqRefl _) (.eqRefl _)
    (value_bound _ _ _ _ _ x)

theorem comparison_of_tracks (B F H m R : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (h : Γ ⊢[PRAAx] images B m R)
    (e : Γ ⊢[PRAAx] tracks B (moments F m) m (pred (m+m)) (precision F H m)) :
    let L := labels B (input B H m (scale F H m)) m
    Γ ⊢[PRAAx] comparison L L (packet F H m) m m R (size H m (scale F H m) R) := by
  refine .andI (close_labels _ _ _ _ _ _ (Common.one_le_succ _) h) ?_
  ipra_enter [hi] with [hb,e] using [subst_tracks,subst_moments,subst_precision,subst_labels,
    subst_input,subst_scale,subst_packet]
  exact distance_congr (sample_sum _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (eighth _ _ _ _ _ hb hi e)

#print axioms near_pair
#print axioms close_labels
#print axioms comparison_of_tracks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

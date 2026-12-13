import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRecovery

/-! A multiplier or a theta entry needs more than correct integer
rounding. Use a finer mesh for a prescribed denominator D, and
control the error against the integer the program actually reads. -/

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
open TerminalLatticeChart (tracks subst_tracks round_at)
open TerminalLatticeMixed (moment scalar height bound multiply_error)
open TerminalTraceGenerator (traces subst_labels)
open TerminalTraceSamples (total at_sample)
open RationalIntegerNormalization (integerCode_congr)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open TerminalGeneratorMixed (mixed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def demand (F H m D : PTm n) := precision F H m * (num 4 + D)
def stage (F H m D : PTm n) := traceCost F m (demand F H m D)
ipra_subst demand
ipra_subst stage

theorem demand_positive (F H m D : PTm n) : Γ ⊢[PRAAx] le one (demand F H m D) :=
  Common.one_le_mul _ _ (Common.one_le_succ _) (le_trans (by ipra_pos) (le_add_right _ _))

theorem scaled_error (B F H m i D : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m)
    (e : Γ ⊢[PRAAx] tracks B (moments F m) m (pred (m+m)) (demand F H m D)) :
    Γ ⊢[PRAAx] distanceBounded (total (labels B (input B H m (scale F H m)) m) m i)
      (TerminalTraceClock.observed (packet F H m) i) one (num 4 + D) := by
  have hd := demand_positive F H m D (Γ := Γ)
  have h := short_comparison _ _ (vector H m) _ _ _ hb hi hd e
  have r := multiply_error _ _ _ _ _ _ hd (bound (multiplier (scale F H m))) h
  have k : Γ ⊢[PRAAx] le (scalar (multiplier (scale F H m))*(m*height (vector H m) m)) (precision F H m) := by
    unfold precision
    exact le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left _ (show Γ ⊢[PRAAx] le one (num 8) by ipra_pos))) (le_succ_self _)
  refine distance_congr (sample_sum _ _ _ _ _).eqSymm (target _ _ _ _ hi) (.eqRefl _) (.eqRefl _) ?_
  exact distance_radius_mono _ _ _ _ _ _ hd (le_trans (by ipra_pos) (le_add_right _ _))
    (le_congr (.eqRefl _) (one_mul _).eqSymm (mul_le_mul_right _ k)) r

theorem mixed_at (B F H m i D : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] tracks B (moments F m) m (pred (m+m)) (demand F H m D)) :
    let U := input B H m (scale F H m)
    Γ ⊢[PRAAx] distanceBounded (total (labels B U m) m i)
      (TerminalTraceClock.observed (traces B U m) i) one D := by
  intro U
  have r := round_at _ _ _ (le_add_right _ _) (scaled_error B F H m i D hb hi e)
  have t := integerCode_congr (at_sample (labels B U m) m m i hi)
  exact distance_congr (.eqRefl _) (embed_congr (t.eqSymm.eqTrans
    (TerminalLatticeCyclic.integer_normal _).eqSymm)) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_den hd (le_add_left _ _) r)

theorem mixed_data (F H m D u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le (stage F H m D) u) :
    Γ ⊢[PRAAx] mixed (observed F m u) (samples F H m u) m D := by
  have hb := (observed_data F m u hm rank).andE₁
  have e := observed_tracks F m u _ hm int rank (demand_positive F H m D) hu
  unfold mixed
  ipra_enter [hi] with [hb,e,hd] using [subst_tracks,subst_observed,subst_moments,subst_demand,subst_samples]
  exact mixed_at _ _ _ _ _ _ hb hi hd e

#print axioms demand_positive
#print axioms scaled_error
#print axioms mixed_at
#print axioms mixed_data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

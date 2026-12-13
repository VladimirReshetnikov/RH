import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceAgreement

/-! At every sufficiently fine labelled grid the first 2m power sums
track the fixed integer trace table of the companion. The table has
indices 0 through 2m−1, so the inclusive cutoff is pred (m+m). -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open RationalGaussianEmbedding (embed)
open TerminalGeneratorGap (divisor)
open TerminalLatticeBlocks (ascending)
open TerminalLatticeChart (tracks)
open TerminalLatticeCyclic (moments initial_at exact_moments subst_moments)
open TerminalLatticeMixed (spectralDemand companion_entries dual_data rootTests
  eigen_of_roots trace_error spectral_final lifted_trace)
open TerminalTraceGenerator (pure)
open TerminalTraceRecovery (trace subst_trace)
open TerminalTraceSamples (total)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def traceCost (F m D : PTm n) :=
  spectralDemand m (one+size F m) (radius F m) (divisor (gap F m)) (pred (m+m)) D

ipra_subst traceCost

theorem refined_roots (F m u D : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le D u) :
    Γ ⊢[PRAAx] rootTests (ascending F m) (observed F m u) m D := by
  have p : Γ ⊢[PRAAx] le (budget F m (anchor F m)) (stage F m u) :=
    le_trans (budget_mono F m _ _ (le_add_right _ _)) (le_add_left _ _)
  have h : Γ ⊢[PRAAx] le D (budget F m (anchor F m+u)) := by
    refine le_trans (le_trans hu (le_add_left u (anchor F m))) (le_trans (le_base_pw hm) ?_)
    unfold budget resolution
    exact le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (le_add_left _ _))) (le_succ_self _)
  have a : Γ ⊢[PRAAx] le (clock F m D) (stage F m u) :=
    le_trans (Order.succ_le_succ (add_le_add_left _ (mul_le_mul_left _ h))) (le_add_right _ _)
  exact (reordered F m (shared F m u) D hm rank hd
    (le_trans p (le_add_right _ _)) (le_trans a (le_add_right _ _))).andE₂.andE₂.andE₂

theorem track_at (F m u D j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le (traceCost F m D) u)
    (hj : Γ ⊢[PRAAx] le j (pred (m+m))) :
    Γ ⊢[PRAAx] distanceBounded (total (pure (observed F m u) m) m j)
      (embed (trace (moments F m) j)) one D := by
  have a := observed_data F m u hm rank
  have t := companion_entries _ _ _ (packet _ _ int)
  have b := dual_data _ _ _ _ a.andE₁ (radius_one _ _)
    (TerminalGeneratorGap.positive _ (gap_positive _ _)) a.andE₂.andE₁ a.andE₂.andE₂.andE₁
  have e : Γ ⊢[PRAAx] le one (traceCost F m D) :=
    Common.one_le_mul _ _ (Common.one_le_succ _) hd
  have v := eigen_of_roots _ _ _ _ a.andE₁ e (refined_roots _ _ _ _ hm rank e hu)
  have z := trace_error _ _ _ _ _ _ _ _ _ _ e t.andE₂ b.andE₂ b.andE₁ v a.andE₂.andE₁ hj
  have h := distance_radius_mono _ _ _ _ _ _ e hd (spectral_final _ _ _ _ _ _ hj) z
  have l : Γ ⊢[PRAAx] lt j (m+m) :=
    le_congr (.eqRefl _) (RationalIntegerNormalization.positive_form
      (le_trans hm (le_add_right _ _))).eqSymm (Order.succ_le_succ hj)
  have r := initial_at _ _ _ _ _ (exact_moments F m int) l
  exact distance_congr (.eqRefl _)
    ((lifted_trace _ _).eqSymm.eqTrans ((SpreadMatrixTrace.trace_eq
      (TerminalLatticeJoint.lift_walk _ _ _)).eqTrans r.eqSymm)) (.eqRefl _) (.eqRefl _) h

theorem observed_tracks (F m u D : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le (traceCost F m D) u) :
    Γ ⊢[PRAAx] tracks (observed F m u) (moments F m) m (pred (m+m)) D := by
  unfold tracks
  ipra_enter [hj] with [hm,int,rank,hd,hu] using [subst_moments,subst_trace]
  exact track_at _ _ _ _ _ hm int rank hd hu hj

#print axioms refined_roots
#print axioms track_at
#print axioms observed_tracks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

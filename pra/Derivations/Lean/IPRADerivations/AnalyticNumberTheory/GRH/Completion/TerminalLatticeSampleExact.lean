import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleNorms

/-! The mesh charged to the projection sources already pays for
exact recovery. Each entry of the common pool therefore decodes
to the original polynomial, in canonical coefficient form. -/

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
open TerminalGeneratorProjection (source subst_source)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def polynomial (L i : PTm n) := entry L (rem i (succ (length L)))
ipra_subst polynomial

theorem stage_covers (F H m D : PTm n) :
    Γ ⊢[PRAAx] le (cost F H m) (stage F H m D) := by
  have h : Γ ⊢[PRAAx] le one (num 4 + D) := le_trans (by ipra_pos) (le_add_right _ _)
  have e : Γ ⊢[PRAAx] le (precision F H m) (demand F H m D) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ h)
  unfold cost stage traceCost TerminalLatticeMixed.spectralDemand TerminalLatticeMixed.budget
  exact mul_le_mul_left _ e

theorem exact_at (F m L D u i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hu : Γ ⊢[PRAAx] le (mesh F m L D) u) :
    let A := observed F m u
    Γ ⊢[PRAAx] relation A m ≐ normalized F m ⋏
      element A m (get (pool F m L u) i) ≐ normalized (polynomial L i) m := by
  have hi := (div_mod_at (Γ := Γ) (x := i) (.eqRefl (succ (length L)))).andE₂
  have h := le_trans (stage_covers F (polynomial L i) m D)
    (le_trans (mesh_at _ _ _ _ _ hi) hu)
  ipra_rw [pool_at F m L u i]
  exact recovery _ _ _ _ hm int rank h

theorem for_index (L i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length L)) :
    Γ ⊢[PRAAx] polynomial L i ≐ entry L i :=
  entry_congr (.eqRefl _) ((LeanProofs.IPRA.Combinatorics.LegendreDigits.dmu
    (Common.pos_of_one_le (Common.one_le_succ (length L))) (q := zero) (by ipra_ring)
    (le_trans hi (le_succ_self _))).andE₂)

#print axioms stage_covers
#print axioms exact_at
#print axioms for_index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

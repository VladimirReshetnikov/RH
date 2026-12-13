import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceTracks

/-! Recover the source relation and a supplied element from
one labelled root grid. The mesh depends only on the two
coefficient lists and the degree. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (F H m : PTm n) := traceCost F m (precision F H m)
def samples (F H m u : PTm n) := input (observed F m u) H m (scale F H m)

ipra_subst cost
ipra_subst samples

theorem certified (F H m u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hu : Γ ⊢[PRAAx] le (cost F H m) u) :
    let L := labels (observed F m u) (samples F H m u) m
    Γ ⊢[PRAAx] comparison L L (packet F H m) m m (radius F m) (size H m (scale F H m) (radius F m)) := by
  have a := observed_data F m u hm rank
  have e := observed_tracks F m u (precision F H m) hm int rank (Common.one_le_succ _) hu
  exact comparison_of_tracks _ _ _ _ _ a.andE₁ a.andE₂.andE₁ e

theorem recovery (F H m u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hu : Γ ⊢[PRAAx] le (cost F H m) u) :
    Γ ⊢[PRAAx] relation (observed F m u) m ≐ normalized F m ⋏
      element (observed F m u) m (samples F H m u) ≐ normalized H m :=
  labelled_recovery F H m u (samples F H m u) _ _ _ hm int rank (radius_one _ _) (fst_pair _ _)
    (certified F H m u hm int rank hu)

theorem computed (F H m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    let u := cost F H m
    Γ ⊢[PRAAx] relation (observed F m u) m ≐ normalized F m ⋏
      element (observed F m u) m (samples F H m u) ≐ normalized H m :=
  recovery _ _ _ _ hm int rank (le_refl _)

#print axioms certified
#print axioms recovery
#print axioms computed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

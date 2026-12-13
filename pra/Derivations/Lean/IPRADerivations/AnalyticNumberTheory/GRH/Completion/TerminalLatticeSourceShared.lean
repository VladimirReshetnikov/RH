import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceReorder

/-! A common list for the labelled analytic limits and for the
finite-prime descent. Its clock pays for both demands before
reading any observations. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (power bound_congr)
open TerminalLatticeMixed (scalarRead rootTests coefficientPacket)
open TerminalLatticeBlocks (ascending ascending_at subst_ascending)
open TerminalCrossScalar (rows row_at subst_rows)
open TerminalEulerQuotient (original subst_original)
open RationalGaussianEmbedding (embed embed_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianExactMonicSampleBounds (samples samples_length radius_positive)
open GaussianExactMonicSampleSeparation (sourceRadius requiredDenominator exact_sample_separation bezoutIdentity)
open GaussianRationalSeparatedDeflation (separation)
open GaussianPolynomialMonicCompanion (monic_head monic_length values_length)
open RationalMonicExactEmbeddingCap (residualNumerator pairGap pair_gap_positive actual_root_rows)
open TerminalGeneratorHankel (images)

open GaussianRationalDistanceOrder (distance_symmetric distance_triangle_same distance_radius_mono
  distance_congr)
open TerminalGeneratorProduct (paired pairedAt pick)
open TerminalGeneratorSeparation (matching)
open TerminalGeneratorCover (permutation invert)
open TerminalGeneratorSide (cover)

open TerminalGeneratorGap (divisor)
open TerminalLatticeJoint (demand subst_demand)

def demandAt (F m : PTm n) := demand m (one+size F m) (radius F m) (divisor (gap F m))
def shared (F m d : PTm n) := stage F m d + clock F m (demandAt F m)
def observed (F m d : PTm n) := table F m (shared F m d)

ipra_subst demandAt [subst_demand]
ipra_subst shared
ipra_subst observed

theorem observed_data (F m d : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    Γ ⊢[PRAAx] length (observed F m d) ≐ m ⋏ images (observed F m d) m (radius F m) ⋏
      separation (observed F m d) (divisor (gap F m)) ⋏
      rootTests (ascending F m) (observed F m d) m (demandAt F m) := by
  have hp : Γ ⊢[PRAAx] le one (demandAt F m) :=
    Common.one_le_mul _ _ (Common.one_le_succ _) (le_trans (Common.one_le_succ _) (le_add_left _ _))
  have p : Γ ⊢[PRAAx] le (budget F m (anchor F m)) (stage F m d) :=
    le_trans (budget_mono F m _ _ (le_add_right _ _)) (le_add_left _ _)
  exact reordered _ _ _ _ hm h hp (le_trans p (le_add_right _ _)) (le_add_left _ _)

theorem observed_labels (F m d r s : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le d r) (hs : Γ ⊢[PRAAx] le d s) :
    Γ ⊢[PRAAx] TerminalLatticeChart.labels (observed F m r) (observed F m s) m d :=
  tables _ _ _ _ _ hm h hd (le_trans (stage_mono _ _ _ _ hr) (le_add_right _ _))
    (le_trans (stage_mono _ _ _ _ hs) (le_add_right _ _))

#print axioms observed_data
#print axioms observed_labels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

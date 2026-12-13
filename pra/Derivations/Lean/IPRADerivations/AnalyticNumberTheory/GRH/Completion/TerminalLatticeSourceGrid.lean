import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointInitial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceMesh

/-! The grid for the finite-prime descent depends only on the original
monic coefficient list. The same construction can fund a larger
precision for the Gram estimates before observing any roots. -/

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

open TerminalLatticeJoint (demand subst_demand)

def precision (F m : PTm n) := demand m (one+size F m) (radius F m) (gap F m)
def grid (F m extra : PTm n) := points F m (clock F m (precision F m + extra))

ipra_subst precision [subst_demand]
ipra_subst grid

theorem precision_positive (F m : PTm n) : Γ ⊢[PRAAx] le one (precision F m) :=
  Common.one_le_mul _ _ (Common.one_le_succ _) (le_trans (Common.one_le_succ _) (le_add_left _ _))

theorem radius_one (F m : PTm n) : Γ ⊢[PRAAx] le one (radius F m) := radius_positive _

theorem grid_data (F m extra : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    Γ ⊢[PRAAx] length (grid F m extra) ≐ m ⋏ images (grid F m extra) m (radius F m) ⋏
      separation (grid F m extra) (gap F m) ⋏ rootTests (ascending F m) (grid F m extra) m (precision F m) := by
  have e := mul_le_mul_left (cost F m) (le_add_right (Γ := Γ) (precision F m) extra)
  exact solve F m _ _ hm h (precision_positive _ _) (Order.succ_le_succ (add_le_add_left _ e))

#print axioms grid_data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceCauchy

/-! Read the solver observations in the fixed label order. Two tables
at sufficiently large clocks satisfy the coordinate-by-coordinate
comparison used by the mixed trace estimates. -/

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

open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode sequence_length)
open TerminalLatticeChart (subst_labels)

def tableBody : PTm 2 := sample (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
def table (F m S : PTm n) := sequence tableBody m (pairT F (pairT m S))
ipra_subst table

theorem table_length (F m S : PTm n) : Γ ⊢[PRAAx] length (table F m S) ≐ m :=
  sequence_length _ _ _

theorem table_at (F m S i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (table F m S) i ≐ sample F m S i := by
  refine (sequence_decode tableBody (x := pairT F (pairT m S)) hi).eqTrans ?_
  ipra_eval [tableBody,subst_sample]

theorem tables (F m S T d : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one d)
    (hs : Γ ⊢[PRAAx] le (stage F m d) S) (ht : Γ ⊢[PRAAx] le (stage F m d) T) :
    Γ ⊢[PRAAx] TerminalLatticeChart.labels (table F m S) (table F m T) m d := by
  unfold TerminalLatticeChart.labels
  ipra_enter [hi] with [hm,h,hd,hs,ht]
  ipra_scope i sh Δ shifting [F,m,S,T,d]
  have u := sample_bound F' m' S' T' d' i hm h hs ht hi
  exact distance_congr (table_at _ _ _ _ hi).eqSymm (table_at _ _ _ _ hi).eqSymm
    (.eqRefl _) (.eqRefl _) (GaussianRationalDistanceOrder.distance_radius_mono_den hd
      (le_add_left _ _) u)

#print axioms tables

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

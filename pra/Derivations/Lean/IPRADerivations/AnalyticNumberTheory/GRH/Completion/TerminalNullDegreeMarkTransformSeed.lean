import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkTransformUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkRationalSeed

/-! Build weighted input buffers by finite addition of individual terms.
Neither construction needs a bound on the marked index. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right)
open GaussianRationalMonicReconstruction (spikeBody spikeData subst_spikeData spike_body_at
  spike_hit spike_miss)
open GaussianRationalCoefficientScaling (qmul_add)
open RationalGaussianEmbedding (embed subst_embed embed_add embed_zero)
open RationalGaussianRealPart (embed_congr)
open RationalPolynomialBuffersGaussianEmbedding (added subst_added added_lookup zeros subst_zeros zeros_lookup)
open RationalArithmetic (select_one select_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gaussianSeed (c j N : PTm n) := sequence spikeBody (succ N) (spikeData j c)
ipra_subst gaussianSeed

theorem weighted_seed (c j N d U w a : PTm n)
    (value : Γ ⊢[PRAAx] lt j (cutoff d U) ⟶ qmul (weight d U w j) (embed c) ≐ a) :
    Γ ⊢[PRAAx] weightedEntries (seed c j N) (gaussianSeed a j N) N d U w := by
  unfold weightedEntries
  ipra_enter [hi,hc] with [value] using [subst_weightedEntry,subst_entry,subst_cutoff,
    subst_gaussianSeed,subst_seed,subst_qmul,subst_weight,subst_embed]
  refine (qmul_congr (.eqRefl _) (embed_congr (seed_at _ _ _ _ hi))).eqTrans ?_
  refine Prf.eqTrans ?_ ((sequence_decode spikeBody hi).eqTrans (spike_body_at _ _ _)).eqSymm
  ipra_scope i sh Δ shifting [j]
  ipra_cases (eq_or_ne i j') as [eq,ne] with [value,hc]
  · refine (qmul_congr (MonomialValue.monomial_congr (congrAp2 remF eq (.eqRefl _)))
      (embed_congr (select_one _ _ _ (eqb_of_eq eq)))).eqTrans ?_
    exact (value.impE (lt_congr eq (.eqRefl _) hc)).eqTrans (spike_hit _ _ _ eq).eqSymm
  · refine (qmul_congr (.eqRefl _) ((embed_congr (select_zero _ _ _ (eqb_of_ne ne))).eqTrans
      embed_zero)).eqTrans ?_
    exact (qmul_zero_right _).eqTrans (spike_miss _ _ _ ne).eqSymm

theorem weighted_zeros (N d U w : PTm n) :
    Γ ⊢[PRAAx] weightedEntries (zeros (succ N)) (GaussianRationalPolynomialBuffers.zeros (succ N))
      N d U w := by
  unfold weightedEntries
  ipra_enter [hi,_hc] using [subst_weightedEntry,subst_entry,subst_cutoff,subst_zeros,
    GaussianRationalPolynomialBuffers.subst_zeros]
  refine (qmul_congr (.eqRefl _) ((embed_congr (zeros_lookup _ _ hi)).eqTrans embed_zero)).eqTrans ?_
  exact (qmul_zero_right _).eqTrans (GaussianRationalPolynomialBuffers.zeros_lookup _ _ hi).eqSymm

theorem weighted_add (P Q A B N d U w : PTm n)
    (ha : Γ ⊢[PRAAx] weightedEntries P A N d U w) (hb : Γ ⊢[PRAAx] weightedEntries Q B N d U w) :
    Γ ⊢[PRAAx] weightedEntries (added P Q (succ N))
      (GaussianRationalPolynomialBuffers.added A B (succ N)) N d U w := by
  unfold weightedEntries
  ipra_enter [hi,hc] with [ha,hb] using [subst_weightedEntries,subst_weightedEntry,subst_entry,
    subst_cutoff,subst_added,GaussianRationalPolynomialBuffers.subst_added]
  refine (qmul_congr (.eqRefl _) ((embed_congr (added_lookup _ _ _ _ hi)).eqTrans
    (embed_add _ _))).eqTrans ?_
  refine (qmul_add _ _ _).eqTrans (Prf.eqTrans ?_
    (GaussianRationalPolynomialBuffers.added_lookup _ _ _ _ hi).eqSymm)
  exact qadd_congr (weighted_entry _ _ _ _ _ _ _ ha hi hc) (weighted_entry _ _ _ _ _ _ _ hb hi hc)

#print axioms weighted_seed
#print axioms weighted_zeros
#print axioms weighted_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

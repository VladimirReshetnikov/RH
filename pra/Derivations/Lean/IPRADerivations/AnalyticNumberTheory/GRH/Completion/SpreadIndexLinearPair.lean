import IPRADerivations.Analysis.Polynomials.Representation.GaussianEmbedding.RationalConstantReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorPrefix
import IPRADerivations.Foundations.RuntimePermutationWords

/-! The single label of a degree-one field reads rational constants
exactly. The identity dictionary pairs every address with itself,
without imposing any lower bound on the sampling mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity identity_lookup subst_identity)
open GaussianRationalConjugation (point point_congr point_embed subst_point)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (subst_distanceBounded)
open MetricTactics (distance_refl)
open RationalGaussianEmbedding (embed)
open RationalPolynomialGaussianEmbedding (read_one)
open TerminalLatticeCyclic (scale_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F L u T R : PTm n}

theorem linear_evaluation (F L u j : PTm n) : Γ ⊢[PRAAx]
    evaluation (pool F one L u) one zero j ≐ embed (entry (polynomial L j) zero) :=
  (target_congr one zero (pool_at F one L u j)).eqTrans
    ((unscaled _ _ _ _ zero (scale_positive _ _ _) (le_refl one)).eqTrans (read_one _ _))

theorem linear_conjugation (F L u v j : PTm n) : Γ ⊢[PRAAx]
    point (evaluation (pool F one L u) one zero j) ≐ evaluation (pool F one L v) one zero j :=
  (point_congr (linear_evaluation F L u j)).eqTrans
    ((point_embed _).eqTrans (linear_evaluation F L v j).eqSymm)

theorem linear_prefix (F L u : PTm n) (hr : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] prefixPartners F one L u zero (identity (length L)) R := by
  unfold prefixPartners
  ipra_enter [hj] with [hr] using [subst_matchedIndex,subst_pool,subst_identity,subst_length]
  ipra_scope j sh Δ shifting [F,L,u]
  have id := identity_lookup _ _ hj
  have e := evaluation_congr (pool F' one L' u') one zero id
  exact .andI (lt_congr id.eqSymm (.eqRefl _) hj)
    (distance_congr ((point_congr e).eqTrans (linear_conjugation _ _ _ u' j)).eqSymm
      (.eqRefl _) (.eqRefl _) (.eqRefl _) (distance_refl hr))

theorem linear_distances (F u : PTm n) (size : Γ ⊢[PRAAx] length L ≐ T)
    (hr : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] partnerDistances (pool F one L u) (identity (succ T)) one zero R := by
  unfold partnerDistances
  ipra_enter [hj] with [hr,size] using [subst_distanceBounded,subst_point,subst_evaluation,
    subst_get,subst_redirect,subst_pool,subst_identity,subst_length]
  ipra_scope j sh Δ shifting [F,L,u,T]
  have h := lt_congr (.eqRefl _) (congrSucc ((pool_size F' one L' u').eqTrans size)) hj
  have id := (read_dictionary (identity (succ T')) hj).eqTrans (identity_lookup _ _ h)
  have e := evaluation_congr (pool F' one L' u') one zero id
  exact distance_congr ((point_congr e).eqTrans (linear_conjugation _ _ _ u' j)).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (distance_refl hr)

#print axioms linear_prefix
#print axioms linear_distances

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

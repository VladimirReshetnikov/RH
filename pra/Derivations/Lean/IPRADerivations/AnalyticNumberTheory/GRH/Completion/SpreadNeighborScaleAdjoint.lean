import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPullAdjoint

/-! Scaling commutes with the adjoint up to conjugation of the scalar.
A real multiple of a self-adjoint form is therefore self-adjoint. An
embedded rational scalar is real, so the rescaled transport of a
self-adjoint trace form at a neighboring rank is self-adjoint, for
every map and every rational scale. The integer scalars
`SourceCoefficientReductionSignedScalar.signed p q` are
`embed (integerCode ⟨p, q⟩)` by definition, so the last two theorems
apply to them as stated. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborScaleAdjoint

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point subst_point point_congr point_mul point_embed)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborTraceScale (scaled subst_scaled entry)
open SpreadNeighborPullAdjoint (self_adjoint_pull)
open RationalGaussianEmbedding (embed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X A s M : PTm n}

theorem scaled_adjoint (h : Γ ⊢[PRAAx] scaled X A s M) :
    Γ ⊢[PRAAx] scaled (adjoint X M M) (adjoint A M M) (point s) M := by
  ipra_enter [hi,hj] with [h] using [subst_scaled,subst_adjoint,subst_cell,subst_qmul,subst_point]
  exact (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (entry h hj hi)).eqTrans
      ((point_mul _ _).eqTrans (qmul_congr (.eqRefl _) (adjoint_at _ _ _ _ _ hj hi).eqSymm)))

theorem scaled_self_adjoint (h : Γ ⊢[PRAAx] scaled X A s M) (hs : Γ ⊢[PRAAx] point s ≐ s)
    (ha : Γ ⊢[PRAAx] same (adjoint A M M) A M M) :
    Γ ⊢[PRAAx] same (adjoint X M M) X M M := by
  ipra_enter [hi,hj] with [h,hs,ha] using [subst_scaled,subst_same,subst_adjoint,subst_cell,
    subst_point]
  exact (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (entry h hj hi)).eqTrans
      ((point_mul _ _).eqTrans
        ((qmul_congr hs (adjoint_at _ _ _ _ _ hj hi).eqSymm).eqTrans
          ((qmul_congr (.eqRefl _) (SpreadMatrixTrace.read ha hi hj)).eqTrans
            (entry h hi hj).eqSymm))))

theorem embed_self_adjoint {q : PTm n} (h : Γ ⊢[PRAAx] scaled X A (embed q) M)
    (ha : Γ ⊢[PRAAx] same (adjoint A M M) A M M) :
    Γ ⊢[PRAAx] same (adjoint X M M) X M M :=
  scaled_self_adjoint h (point_embed q) ha

theorem scaled_pull_self_adjoint {T Z S N q : PTm n}
    (h : Γ ⊢[PRAAx] same (adjoint T N N) T N N)
    (v : Γ ⊢[PRAAx] scaled S (pull T Z N) (embed q) N) :
    Γ ⊢[PRAAx] same (adjoint S N N) S N N :=
  embed_self_adjoint v (self_adjoint_pull Z h)

#print axioms scaled_adjoint
#print axioms scaled_pull_self_adjoint

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborScaleAdjoint

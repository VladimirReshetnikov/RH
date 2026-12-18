import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSum
import IPRADerivations.Combinatorics.FiniteRetraction

/-! # Reindex sums along an explicit bijection of finite intervals -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPermutationSum

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds embeds_at size_eq)
open GaussianRationalPermutationSum (boundedRange inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2} {N M x : PTm n}

theorem of_embeddings (h : Γ ⊢[PRAAx] embeds F G N M x) (k : Γ ⊢[PRAAx] embeds G F M N x) :
    Γ ⊢[PRAAx] permutes F G N x := by
  have e := size_eq h k
  ipra_rw [e.eqSymm] at h using [subst_embeds]
  ipra_rw [e.eqSymm] at k using [subst_embeds]
  unfold permutes boundedRange inverseLaw
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · ipra_enter [hi] with [h] using [subst_embeds]
    exact (embeds_at h hi).andE₁
  · ipra_enter [hi] with [k] using [subst_embeds]
    exact (embeds_at k hi).andE₁
  · ipra_enter [hi] with [h] using [subst_embeds]
    exact (embeds_at h hi).andE₂
  · ipra_enter [hi] with [k] using [subst_embeds]
    exact (embeds_at k hi).andE₂

#print axioms of_embeddings

end LeanProofs.IPRA.Analysis.RationalPermutationSum

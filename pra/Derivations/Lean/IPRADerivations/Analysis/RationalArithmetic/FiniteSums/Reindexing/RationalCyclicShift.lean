import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalCyclicShift
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart

/-! # Cyclic reindexing of rational sums

Transport the Gaussian permutation rule along the real embedding.
Only the two sums need to be canonical, which follows from their construction. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalCyclicShift

open_ipra
open RationalGaussianEmbedding (embed scalarZero subst_embed)
open RationalGaussianRealPart (embedBody embed_congr embed_sum)
open RationalFiniteSum (sum_well_formed)
open RationalNormalForm (normalize_fixed_point)
open RationalArithmetic (recode)
open GaussianRationalCyclicShift (sum_shifted shifted_at data subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_eq_of_embed (f g : PTm 2) (N x y : PTm n)
    (e : Γ ⊢[PRAAx] embed (RationalFiniteSum.sum f N x) ≐ embed (RationalFiniteSum.sum g N y)) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum f N x ≐ RationalFiniteSum.sum g N y := by
  let r := RationalFiniteSum.sum f N x
  let s := RationalFiniteSum.sum g N y
  have first := (fst_pair (recode r) scalarZero).eqSymm.eqTrans
    ((congrFst e).eqTrans (fst_pair (recode s) scalarZero))
  exact (normalize_fixed_point _ (sum_well_formed f N x)).eqSymm.eqTrans
    (first.eqTrans (normalize_fixed_point _ (sum_well_formed g N y)))

theorem sum_eq_of_shift (f g : PTm 2) (N a x y : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] le a N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (rem (Syn.shift a + var 0) (Syn.shift N)) (Syn.shift x) ≐
        inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum f N x ≐ RationalFiniteSum.sum g N y := by
  apply sum_eq_of_embed
  refine (embed_sum f N x).eqTrans ((sum_shifted (embedBody f) N a x hN ha).eqSymm.eqTrans
    (Prf.eqTrans ?_ (embed_sum g N y).eqSymm))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_data]
  refine (shifted_at _ _ _ _ _).eqTrans ?_
  simpa only [inst2,embedBody,subst_embed,Syn.shift] using embed_congr (h.allOpen.wk.impE hi)

#print axioms sum_eq_of_shift

end LeanProofs.IPRA.Analysis.RationalCyclicShift

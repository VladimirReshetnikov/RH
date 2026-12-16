import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalInvariantPairing

/-! # Reindex a sum even when the rational representatives differ -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPermutationSum

open_ipra
open RationalSignedPairing (moved moved_at)
open RationalFiniteSum (sum sum_ext termwiseEq subst_term)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_values {p q f g : PTm 2} {N x y z : PTm n}
    (perm : Γ ⊢[PRAAx] permutes p q N z)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalEq (inst2 f (inst2 p (var 0) (Syn.shift z)) (Syn.shift x))
        (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] sum f N x ≐ sum g N y := by
  have eq : Γ ⊢[PRAAx] reindexes f (moved p f) p N x (pairT z x) z := by
    unfold reindexes
    ipra_enter [_hi] using [subst_inst2,subst_pairT]
    exact (moved_at _ _ _ _ _).eqSymm
  refine (sum_eq perm eq).eqTrans ?_
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hi] using [subst_rationalEq,subst_term,subst_pairT,subst_inst2]
  exact rationalEq_trans (rationalEq_of_eq (moved_at _ _ _ _ _)) (h.allOpen.wk.impE hi)

#print axioms sum_values

end LeanProofs.IPRA.Analysis.RationalPermutationSum

import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalReindexValues
import IPRADerivations.Foundations.SignedSums

/-! # Reindexing natural and signed sums by a bounded permutation

The inverse need only hold on the summation range. The permutation
and the two summand families can have independent parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalPermutationSum

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalDivision (rationalEq_of_eq)
open RationalOrthogonalBasis (natCode_inj)
open RationalSumConstants (sum_nat_codes)
open private pull pull_at from IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalReindexValues

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q f g : PTm 2} {N x y z : PTm n}

theorem sum_natural (perm : Γ ⊢[PRAAx] permutes p q N z)
    (h : Γ ⊢[PRAAx] reindexes f g p N x y z) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ ap2 (sumF g) N y := by
  apply natCode_inj
  apply rationalEq_of_eq
  refine (sum_nat_codes f N x).eqSymm.eqTrans ((sum_eq perm ?_).eqTrans (sum_nat_codes g N y))
  unfold reindexes
  ipra_enter [hi] with [h] using [subst_reindexes,subst_inst2]
  simpa only [inst2,subst_natCode] using natCode_congr (reindex_at h hi)

private def pulled (p : PTm 2) (F : ZB) : ZB := ⟨pull p F.pos,pull p F.neg⟩

private theorem sum_pulled (f : PTm 2) (x : PTm n) (perm : Γ ⊢[PRAAx] permutes p q N z) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ ap2 (sumF (pull p f)) N (pairT z x) := by
  apply sum_natural perm
  unfold reindexes
  ipra_enter [_hi] using [subst_inst2,subst_pairT]
  exact (pull_at _ _ _ _ _).eqSymm

theorem sum_signed {F G : ZB} (perm : Γ ⊢[PRAAx] permutes p q N z)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (F.val (inst2 p (var 0) (Syn.shift z)) (Syn.shift x))
        (G.val (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ZT.eq (F.sum N x) (G.sum N y) := by
  have a : Γ ⊢[PRAAx] ZT.eq (F.sum N x) ((pulled p F).sum N (pairT z x)) :=
    congrAdd (sum_pulled F.pos x perm) (sum_pulled F.neg x perm).eqSymm
  refine ZT.derive ((ZT.toZ_eq a).trans (ZB.toZ_sum_congr _ _ _ _ _ ?_))
  ipra_enter [hi] using [ZB.subst_val,subst_pairT]
  have t := h.allOpen.wk.impE hi
  exact (congrAdd (pull_at p F.pos _ _ _) (.eqRefl _)).eqTrans
    (t.eqTrans (congrAdd (.eqRefl _) (pull_at p F.neg _ _ _).eqSymm))

#print axioms sum_natural
#print axioms sum_signed

end LeanProofs.IPRA.Analysis.RationalPermutationSum

import IPRADerivations.Combinatorics.FiniteRetraction
import IPRADerivations.Foundations.RuntimePermutationInvolution
import IPRADerivations.Foundations.SignedSums

/-! # Signed sums over a finite interval with a computable reindexing

The summands and the reindexing can use three different parameter codes.
Agreement of the signed values suffices even when the positive and negative
parts represent the same integer in different ways. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Combinatorics.FiniteRetraction

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthFiniteInvolution
  (involutionMappedBody involution_mapped_at sum_reindex_left_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N x y z : PTm n}
variable {p q : PTm 2} {f g : ZB}

private theorem first_at (p : PTm 2) (i z y : PTm n) :
    Γ ⊢[PRAAx] inst2 (fstB p) i (pairT z y) ≐ inst2 p i z := by
  rw [inst2_fstB]
  exact congrInst2 _ (.eqRefl _) (fst_pair _ _)

private theorem second_at (g : PTm 2) (i z y : PTm n) :
    Γ ⊢[PRAAx] inst2 (sndB g) i (pairT z y) ≐ inst2 g i y := by
  rw [inst2_sndB]
  exact congrInst2 _ (.eqRefl _) (snd_pair _ _)

private def mapped (g p : PTm 2) := involutionMappedBody (sndB g) (fstB p)

private theorem mapped_at (g p : PTm 2) (i z y : PTm n) :
    Γ ⊢[PRAAx] inst2 (mapped g p) i (pairT z y) ≐ inst2 g (inst2 p i z) y := by
  unfold mapped
  rw [involution_mapped_at]
  exact (second_at _ _ _ _).eqTrans (congrInst2 _ (first_at _ _ _ _) (.eqRefl _))

private theorem mapped_sum (g : PTm 2) (y : PTm n) (h : Γ ⊢[PRAAx] embeds p q N N z) :
    Γ ⊢[PRAAx] ap2 (sumF (mapped g p)) N (pairT z y) ≐ ap2 (sumF g) N y := by
  have e : Γ ⊢[PRAAx] embeds (fstB p) (fstB q) N N (pairT z y) := by
    unfold embeds
    ipra_enter [hi] with [h] using [subst_embeds]
    have a := embeds_at h hi
    exact .andI (lt_congr (first_at _ _ _ _).eqSymm (.eqRefl _) a.andE₁)
      ((first_at _ _ _ _).eqTrans ((congrInst2 q (first_at _ _ _ _) (.eqRefl _)).eqTrans a.andE₂))
  refine (sum_reindex_left_inverse _ _ _ _ _ e).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_hi]
  exact second_at _ _ _ _

theorem signed_sum (h : Γ ⊢[PRAAx] embeds p q N N z)
    (a : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (f.val (var 0) (Syn.shift x)) (g.val (inst2 p (var 0) (Syn.shift z)) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ZT.eq (f.sum N x) (g.sum N y) := by
  apply ZT.derive
  refine (ZB.toZ_sum_congr f ⟨mapped g.pos p,mapped g.neg p⟩ x (pairT z y) N ?_).trans ?_
  · ipra_enter [hi]
    apply ZT.derive
    refine (ZT.toZ_eq (a.allOpen.wk.impE hi)).trans ?_
    simp only [ZB.toZ_val]
    rw [natEq (mapped_at _ _ _ _ _),natEq (mapped_at _ _ _ _ _)]
    rfl
  simp only [ZB.toZ_sum]
  rw [natEq (mapped_sum _ _ h),natEq (mapped_sum _ _ h)]

#print axioms signed_sum

end LeanProofs.IPRA.Combinatorics.FiniteRetraction

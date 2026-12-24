import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CofactorInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitAction
import IPRADerivations.Combinatorics.SignedReindex
import IPRADerivations.Core.EvalTactics

/-! # Reindexing signed sums by a unit modulo the length

Multiplication by the inverse recovers the original index. The two
summands may use independent parameters and different signed
representations of the same value. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds signed_sum)
open ModularArithmetic (inverseResidue subst_inverseResidue inverse_residue_mul undo_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def forwardMap : PTm 2 := rem (fstT (var 1) * var 0) (sndT (var 1))

private def reverseMap : PTm 2 :=
  rem (inverseResidue (fstT (var 1)) (sndT (var 1)) * var 0) (sndT (var 1))

private theorem forward_at (s N i : PTm n) :
    Γ ⊢[PRAAx] inst2 forwardMap i (pairT s N) ≐ rem (s*i) N := by
  ipra_eval [forwardMap,rem]

private theorem reverse_at (s N i : PTm n) :
    Γ ⊢[PRAAx] inst2 reverseMap i (pairT s N) ≐ rem (inverseResidue s N*i) N := by
  ipra_eval [reverseMap,rem,subst_inverseResidue]

private theorem permutation {N s : PTm n} (hn : Γ ⊢[PRAAx] le one N)
    (us : Γ ⊢[PRAAx] gcd s N ≐ one) :
    Γ ⊢[PRAAx] embeds forwardMap reverseMap N N (pairT s N) := by
  have pos := Common.pos_of_one_le hn
  have inv := (rem_of_eq (mul_comm s (inverseResidue s N))).eqTrans (inverse_residue_mul s N pos us)
  unfold embeds
  ipra_enter [hi] with [hn,inv] using [subst_pairT,subst_inverseResidue,rem,subst_ap2]
  ipra_rw* [forward_at,reverse_at] using [subst_inst2]
  exact .andI (div_mod_at (Common.pos_of_one_le hn)).andE₂ (undo_unit _ _ _ _ hn inv hi)

theorem sum_eq_of_pos (f g : ZB) (x y : PTm n) {N s : PTm n}
    (hn : Γ ⊢[PRAAx] le one N) (us : Γ ⊢[PRAAx] gcd s N ≐ one)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (f.val (var 0) (Syn.shift x))
        (g.val (rem (Syn.shift s * var 0) (Syn.shift N)) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ZT.eq (f.sum N x) (g.sum N y) := by
  refine signed_sum (permutation hn us) ?_
  ipra_enter [hi] using [subst_pairT]
  ipra_rw [forward_at] using [ZB.subst_val,ZT.subst_eq]
  exact h.allOpen.wk.impE hi

theorem sum_eq (f g : ZB) (x y : PTm n) {N s : PTm n}
    (hn : Γ ⊢[PRAAx] le two N) (us : Γ ⊢[PRAAx] gcd s N ≐ one)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (f.val (var 0) (Syn.shift x))
        (g.val (rem (Syn.shift s * var 0) (Syn.shift N)) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ZT.eq (f.sum N x) (g.sum N y) :=
  sum_eq_of_pos f g x y (le_trans Common.one_le_two hn) us h

#print axioms sum_eq_of_pos
#print axioms sum_eq

end LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

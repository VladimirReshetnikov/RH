import IPRADerivations.Combinatorics.PermutationAverage
import IPRADerivations.Foundations.SignedSumDifference
import IPRADerivations.Foundations.FiniteLargestFiber

/-! # Updates by an averaged multiplicity

If an update multiplies f by 1−L and the mean of L on each family
of translates is C, then the total is multiplied by 1−C. A useful
sufficient condition for the mean is that each possible translate
counts a fiber of a single map. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.Combinatorics.PermutationAverage

open_ipra exports
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiniteLargestFiber (count class_counts_total)
open SignedIncidence (weighted weighted_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M B C x y z u w i j : PTm n}
variable {f g : ZB} {L p q : PTm 2}

theorem row_of_fibers (d : PTm 2)
    (ran : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (B*C)) ⟶
      lt (inst2 d (var 0) (Syn.shift w)) (Syn.shift B)))
    (fib : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift B) ⟶
      inst2 L (inst2 p (Syn.shift i) (pairT (var 0) (Syn.shift u))) (Syn.shift y) ≐
        count d (Syn.shift (B*C)) (Syn.shift w) (var 0))) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (hits L p))) B (pairT i (pairT y u)) ≐ B*C := by
  refine Prf.eqTrans ?_ (class_counts_total d _ _ _ ran)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj]
  have e := fib.allOpen.wk.impE hj
  simp only [Syn.shift,PTm.subst_mul] at e
  exact (hits_row _ _ _ _ _ _).eqTrans e

def update (f g : ZB) (L : PTm 2) (M x z y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    ZT.eq (g.val (var 0) (Syn.shift z))
      ((ZT.ofNat one - ZT.ofNat (inst2 L (var 0) (Syn.shift y))) * f.val (var 0) (Syn.shift x)))

ipra_subst update [Syn.shift_subst,Syn.subst_shift,ZT.subst_eq,ZT.subst_mul,
  ZT.subst_sub,ZT.subst_ofNat,ZB.subst_val,subst_inst2]

theorem update_at (h : Γ ⊢[PRAAx] update f g L M x z y) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] ZT.eq (g.val i z) ((ZT.ofNat one - ZT.ofNat (inst2 L i y)) * f.val i x) := by
  unfold update at h
  ipra_elim h at i with [hi] using [ZT.subst_eq,ZT.subst_mul,ZT.subst_sub,ZT.subst_ofNat,
    ZB.subst_val,subst_inst2]

theorem difference_sum (h : Γ ⊢[PRAAx] update f g L M x z y) :
    ZT.toZ Γ (g.sum M z) =
      ZT.toZ Γ (f.sum M x) - ZT.toZ Γ ((weighted f L).sum M (pairT x y)) := by
  refine Eq.trans ?_ (SignedSumDifference.total _ _ _ _ _)
  refine ZB.toZ_sum_congr _ _ _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_update]
  apply ZT.derive
  rw [ZT.toZ_eq (update_at h hi),SignedSumDifference.value,weighted_at,ZT.toZ_mul,ZT.toZ_sub]
  simp only [ZT.toZ_ofNat,Q.mk_one,map_one]
  ring

theorem update_sum (hb : Γ ⊢[PRAAx] le one B) (a : Γ ⊢[PRAAx] moves p q M B u)
    (b : Γ ⊢[PRAAx] invariant f p M B x u) (c : Γ ⊢[PRAAx] average L p M B C y u)
    (h : Γ ⊢[PRAAx] update f g L M x z y) :
    Γ ⊢[PRAAx] ZT.eq (g.sum M z) ((ZT.ofNat one - ZT.ofNat C) * f.sum M x) := by
  apply ZT.derive
  rw [difference_sum h,ZT.toZ_eq (weighted_sum hb a b c),ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_sub]
  simp only [ZT.toZ_ofNat,Q.mk_one,map_one]
  ring

#print axioms row_of_fibers
#print axioms update_sum

end LeanProofs.IPRA.Combinatorics.PermutationAverage

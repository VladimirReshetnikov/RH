import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithClassActionBody
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueInjection

/-! Count isometries with a fixed second endpoint. A chosen
isometry induces injections in both directions by left multiplication.
The first endpoint may vary between different primes. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open SpreadNeighborSplitChart (halfRank)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SpreadResidueInjection (count_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k q l t m : PTm n}

variable (s e : PTm n) (ht : Γ ⊢[PRAAx] prime t) (hm : Γ ⊢[PRAAx] le m (halfRank s e))
  (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
  (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
include ht hm hp hk hq hl

theorem move_le (h : Γ ⊢[PRAAx] related s e t m p k) :
    Γ ⊢[PRAAx] le (isoCount s e p k q l) (isoCount s e t m q l) := by
  let x := moveArgs s e t m p k q l (forward s e t m p k zero) (backward s e t m p k zero)
  refine le_congr (Common.mul_one_right _) (sum_one_body _ zero)
    (count_lower moveF moveG one _ _ x zero one ?_)
  unfold x
  ipra_enter [hi] with [ht,hm,hp,hk,hq,hl,h] using [subst_prime,subst_halfRank,subst_related,
    subst_isoCount,subst_moveArgs,subst_forward,subst_backward]
  have a := iso_sound _ _ ht hm hp hk (i := zero) h
  have r := move_spec _ _ ht hm hp hk hq hl a hi
  have u := move_cancel _ _ ht hm hp hk hq hl a hi
  refine .andI (lt_congr (moveF_at _ _ _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _) r.andE₁)
    (.andI ?_ (by simp [inst2]; exact le_refl _))
  exact (congrInst2 moveG (moveF_at _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    ((moveG_at _ _ _ _ _ _ _ _ _ _ _).eqTrans u)

theorem isoCount_left (h : Γ ⊢[PRAAx] related s e t m p k) :
    Γ ⊢[PRAAx] isoCount s e p k q l ≐ isoCount s e t m q l :=
  le_antisymm (move_le s e ht hm hp hk hq hl h)
    (move_le s e hp hk ht hm hq hl (related_symm s e ht hm hp hk h))

#print axioms move_le
#print axioms isoCount_left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

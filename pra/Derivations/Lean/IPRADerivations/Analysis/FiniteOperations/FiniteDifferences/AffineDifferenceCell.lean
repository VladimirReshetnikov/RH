import IPRADerivations.Core.SignedLinearCombination
import IPRADerivations.Core.SubstCommand

/-! # Forward differences after multiplication by an affine factor

For a factor with current value u and increment β the new difference
of order j uses just the old differences of orders j and j−1. The
second coefficient vanishes in row zero. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.AffineDifference

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {u u' β v v' t t' w : ZT n}

def update (u β : ZT n) (j : PTm n) (current prev : ZT n) :=
  (u + ZT.ofNat j * β) * current + ZT.ofNat j * β * prev

ipra_subst update [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]

theorem base (u β v t : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (update u β zero v t) (u * v) := by
  ipra_lc [update]

theorem support_zero (u β t : ZT n) (hv : Γ ⊢[PRAAx] ZT.eq v (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] ZT.eq (update u β zero v t) (ZT.ofNat zero) := by
  ipra_zlc [update] ZT.toZ Γ u * hv

theorem support (u β : ZT n) (j : PTm n)
    (hv : Γ ⊢[PRAAx] ZT.eq v (ZT.ofNat zero)) (ht : Γ ⊢[PRAAx] ZT.eq t (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] ZT.eq (update u β j v t) (ZT.ofNat zero) := by
  ipra_zlc [update] (ZT.toZ Γ u + 𝔞 j * ZT.toZ Γ β) * hv + 𝔞 j * ZT.toZ Γ β * ht

theorem advance_zero (t t' : ZT n)
    (hu : Γ ⊢[PRAAx] ZT.eq u' (u + β)) (hv : Γ ⊢[PRAAx] ZT.eq v' (v + w)) :
    Γ ⊢[PRAAx] ZT.eq (update u' β zero v' t')
      (update u β zero v t + update u β (succ zero) w v) := by
  ipra_zlc [update] ZT.toZ Γ v' * hu + ZT.toZ Γ (u + β) * hv

theorem advance_succ (p : PTm n)
    (hu : Γ ⊢[PRAAx] ZT.eq u' (u + β)) (hv : Γ ⊢[PRAAx] ZT.eq v' (v + w))
    (ht : Γ ⊢[PRAAx] ZT.eq t' (t + v)) :
    Γ ⊢[PRAAx] ZT.eq (update u' β (succ p) v' t')
      (update u β (succ p) v t + update u β (succ (succ p)) w v) := by
  ipra_zlc [update] ZT.toZ Γ v' * hu +
    (ZT.toZ Γ u + 𝔞 (succ (succ p)) * ZT.toZ Γ β) * hv +
    𝔞 (succ p) * ZT.toZ Γ β * ht

#print axioms base
#print axioms support_zero
#print axioms support
#print axioms advance_zero
#print axioms advance_succ

end LeanProofs.IPRA.Analysis.AffineDifference

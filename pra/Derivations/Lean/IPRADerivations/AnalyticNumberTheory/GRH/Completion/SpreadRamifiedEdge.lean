import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedUnit

/-! Write a transposed difference as a fixed two-term linear
combination of signed coordinates. The endpoint masks let the same
identity cover both endpoints and the interior. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTensor

open_ipra
open LeanProofs.IPRA.Signum (sg sg_zero)
open SpreadRamifiedDifference (column pad pad_at padBody padTerm diff_at)
open SpreadRamifiedArray (transform transform_at unpack row)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mask (z i : PTm n) := sg i * sg (monus z (pred i))
def slot (z j i : PTm n) := j*z+pred i
def edge (z i : PTm n) (u : ZT n) := ZT.ofNat (mask z i) * u

ipra_subst mask [sg]
ipra_subst slot
ipra_subst edge

private theorem component (g : PTm 2) (z j i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (padBody (offB g)) i (pairT z (pairT (j*z) x)) ≐
      mask z i * inst2 g (slot z j i) x := by
  rw [pad_at]
  unfold padTerm mask slot
  ipra_rw [fst_pair,snd_pair,inst2_offB_pair]

theorem edge_at (z j i x : PTm n) :
    ZT.toZ Γ ((pad row).val i (pairT z (pairT (j*z) x))) =
      ZT.toZ Γ (edge z i (unpack.val (slot z j i) x)) := by
  rw [ZB.toZ_val,edge,ZT.toZ_mul,ZT.toZ_ofNat,ZB.toZ_val]
  unfold pad row
  rw [natEq (component unpack.pos z j i x),natEq (component unpack.neg z j i x)]
  simp only [Q.mk_mul,map_mul,mul_sub]

theorem difference (K z x i j : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hi : Γ ⊢[PRAAx] lt i (succ z)) (hj : Γ ⊢[PRAAx] lt j K) :
    ZT.toZ Γ (unpack.val (i*K+j) (transform K z x)) =
      ZT.toZ Γ (edge z (succ i) (unpack.val (slot z j (succ i)) x)) -
      ZT.toZ Γ (edge z i (unpack.val (slot z j i) x)) := by
  rw [transform_at _ _ _ _ _ hK hi hj,column,diff_at,edge_at,edge_at]

theorem inactive (z i : PTm n) (u : ZT n) (h : Γ ⊢[PRAAx] le z (pred i)) :
    ZT.toZ Γ (edge z i u) = 0 := by
  have m : Γ ⊢[PRAAx] mask z i ≐ zero := by
    unfold mask
    ipra_rw [show Γ ⊢[PRAAx] monus z (pred i) ≐ zero from h,sg_zero,mul_zero]
  rw [edge,ZT.toZ_mul,ZT.toZ_ofNat,natEq m]
  simp

#print axioms difference

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTensor

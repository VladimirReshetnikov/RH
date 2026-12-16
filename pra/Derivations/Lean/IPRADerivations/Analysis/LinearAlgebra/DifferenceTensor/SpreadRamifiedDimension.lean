import IPRADerivations.Core.OrderTactics
import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.LogicTactics

/-! The numerical consequence of the difference basis on a product
of cyclic orbits. If an orbit has side length Z = z+1, the retained
fraction of the source is z^f / Z^f. The dimension identity implies
the loss used for spread selection and the factor two used for the
index product. The grid counts satisfy the identity exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.SpreadRamifiedDimension

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ratio (z f d s : PTm n) := pw (succ z) f*s ≐ pw z f*d

ipra_subst ratio

private theorem step (z j : PTm n)
    (ih : Γ ⊢[PRAAx] le (succ z*pw (succ z) j) (succ z*pw z j+j*pw (succ z) j)) :
    Γ ⊢[PRAAx] le (succ z*pw (succ z) (succ j))
      (succ z*pw z (succ j)+succ j*pw (succ z) (succ j)) := by
  ipra_rw* [pw_succ]
  ipra_le 𝔞 z * sl ih + 𝔞 j * 𝔞 (pw (succ z) j)

theorem boundary (z f : PTm n) :
    Γ ⊢[PRAAx] le (succ z*pw (succ z) f) (succ z*pw z f+f*pw (succ z) f) := by
  ipra_induct f
  · ipra_rw* [pw_zero]
    ipra_le!
  · ipra_step [ih]
    exact step _ _ ih

theorem estimates (z f d s : PTm n) (dims : Γ ⊢[PRAAx] ratio z f d s) :
    Γ ⊢[PRAAx] le s d ⋏ le (succ z*d) (succ z*s+f*d) := by
  unfold ratio at dims
  have pos := pw_one_le (Γ := Γ) (Common.one_le_succ z) f
  have sub : Γ ⊢[PRAAx] le (pw z f) (pw (succ z) f) := by
    ipra_pow_le with [le_succ_self z]
  refine .andI (Common.mul_cancel_le pos ?_) (Common.mul_cancel_le pos ?_)
  · ipra_rw [dims]
    exact mul_le_mul_right d sub
  · have loss := boundary (Γ := Γ) z f
    have eq := natEq dims
    ipra_le 𝔞 d * sl loss with (𝔞 z + 1) * eq

theorem loss (A d s f Z : PTm n)
    (hZ : Γ ⊢[PRAAx] le one Z)
    (small : Γ ⊢[PRAAx] le (A*f) Z)
    (dim : Γ ⊢[PRAAx] le (Z*d) (Z*s+f*d)) :
    Γ ⊢[PRAAx] le (A*d) (A*s+d) :=
  Common.mul_cancel_le hZ (by ipra_le 𝔞 A * sl dim + 𝔞 d * sl small)

theorem positive (A d s : PTm n)
    (hA : Γ ⊢[PRAAx] le two A) (hd : Γ ⊢[PRAAx] le one d)
    (dim : Γ ⊢[PRAAx] le (A*d) (A*s+d)) : Γ ⊢[PRAAx] le one s :=
  OrderTactics.one_le_of_mul_right (a := A)
    (by ipra_le sl dim + 𝔞 d * sl hA + sl hd)

def count (c Z f : PTm n) := c*pw Z f

ipra_subst count

theorem exact_ratio (c z f : PTm n) :
    Γ ⊢[PRAAx] ratio z f (count c (succ z) f) (count c z f) := by
  unfold ratio count
  ipra_ring

theorem retained_fraction (c z f K : PTm n)
    (small : Γ ⊢[PRAAx] le ((K+one)*f) (succ z)) :
    Γ ⊢[PRAAx] le (K*count c (succ z) f) ((K+one)*count c z f) := by
  have h := loss (K+one) _ _ f (succ z) (Common.one_le_succ z) small
    (estimates _ _ _ _ (exact_ratio c z f)).andE₂
  ipra_le sl h

theorem index (z f d s : PTm n) (dims : Γ ⊢[PRAAx] ratio z f d s)
    (small : Γ ⊢[PRAAx] le (two*f) (succ z)) :
    Γ ⊢[PRAAx] le d (two*s) := by
  have paid := loss two d s f (succ z) (Common.one_le_succ z) small
    (estimates z f d s dims).andE₂
  ipra_le sl paid

#print axioms retained_fraction
#print axioms estimates
#print axioms index

/-- The residual dimension loss allowed after restricting the source. -/
theorem projected_fraction (K d k L r q : PTm n)
    (src : Γ ⊢[PRAAx] le (two*(K+one)*d) (two*(K+one)*k+d))
    (room : Γ ⊢[PRAAx] le (two*(K+one)*L+d) (two*(K+one)*d+two*r))
    (bound : Γ ⊢[PRAAx] le (k+r) (q+L)) :
    Γ ⊢[PRAAx] le (K*r) ((K+one)*q) := by
  apply Common.mul_cancel_le Common.one_le_two
  ipra_le sl src + sl room + 2 * (𝔞 K + 1) * sl bound

#print axioms projected_fraction

end LeanProofs.IPRA.Analysis.SpreadRamifiedDimension

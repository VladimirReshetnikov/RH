import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborReflexive

/-! Split local neighbor relation over R=Z/p². A vector (u,w)
belongs when u is in Rv and w is orthogonal to v. We verify
isotropy and give a two-coordinate criterion for membership in
the orthogonal complement. This criterion reconstructs a scalar,
so in these coordinates the local relation is self-dual. The
choice of integral split coordinates on a lattice is separate. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplit

open_ipra
open SpreadNeighborPlaces (multiple subst_multiple)
open SpreadNeighborKernel (annihilates dot scaled scaled_sum scaled_at body_at subst_annihilates)
open SpreadNeighborTest (detects subst_detects)
open SpreadNeighborNormalize (two_square)
open SpreadNeighborReflexive (coefficient double_annihilator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def member (v u w : PTm 2) (p i x y z a : PTm n) :=
  multiple v u p i x y a ⋏ annihilates v w p i x z

def dual (v u w : PTm 2) (p i x y z : PTm n) :=
  detects v u p i x y ⋏ annihilates v w p i x z

ipra_subst member [subst_multiple,subst_annihilates]
ipra_subst dual [subst_detects,subst_annihilates]

theorem scalar (v u w : PTm 2) (p i x y z a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] multiple v u p i x y a) :
    Γ ⊢[PRAAx] rem (dot u w i y z) (p*p) ≐ rem (a*dot v w i x z) (p*p) := by
  have pos := Common.pos_of_two_le (two_square hp)
  refine .eqTrans ?_ (congrAp2 remF (scaled_sum v w i a x z) (.eqRefl _))
  refine rem_sum_congr _ _ _ _ _ pos ?_
  ipra_enter [ht] with [hp]
  ipra_rw [scaled_at,body_at u w,body_at v w]
  exact (rem_mul_congr (Common.pos_of_two_le (two_square hp))
    (h.allOpen.wk.impE ht) (.eqRefl _)).eqTrans (congrAp2 remF (mul_assoc _ _ _) (.eqRefl _))

theorem vanishes (v u w : PTm 2) (p i x y z a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] multiple v u p i x y a) (r : Γ ⊢[PRAAx] annihilates v w p i x z) :
    Γ ⊢[PRAAx] annihilates u w p i y z := by
  refine (scalar _ _ _ _ _ _ _ _ _ hp h).eqTrans ?_
  refine (Euler.rem_mul_rem (two_square hp) _ _).eqSymm.eqTrans ?_
  unfold annihilates at r
  ipra_rw [r,mul_zero,rem_zero]

theorem isotropic (v u w u' w' : PTm 2) (p i x y z a y' z' a' : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] member v u w p i x y z a)
    (g : Γ ⊢[PRAAx] member v u' w' p i x y' z' a') :
    Γ ⊢[PRAAx] annihilates u w' p i y z' ⋏ annihilates u' w p i y' z :=
  .andI (vanishes _ _ _ _ _ _ _ _ _ hp h.andE₁ g.andE₂)
    (vanishes _ _ _ _ _ _ _ _ _ hp g.andE₁ h.andE₂)

theorem contains (v w : PTm 2) (p i x z : PTm n) (h : Γ ⊢[PRAAx] annihilates v w p i x z) :
    Γ ⊢[PRAAx] member v v w p i x x z one := by
  refine .andI ?_ h
  ipra_enter [ht]
  exact congrAp2 remF (one_mul _).eqSymm (.eqRefl _)

theorem to_dual (v u w : PTm 2) (p i x y z a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] member v u w p i x y z a) :
    Γ ⊢[PRAAx] dual v u w p i x y z := by
  have m := h.andE₁
  refine .andI ?_ h.andE₂
  ipra_enter [r] with [hp,m] using [subst_multiple,subst_annihilates]
  exact vanishes _ _ _ _ _ _ _ _ _ hp m r

theorem from_dual (v u w : PTm 2) (p i x y z : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] dual v u w p i x y z) :
    Γ ⊢[PRAAx] member v u w p i x y z (coefficient v u p i x y) :=
  .andI (double_annihilator _ _ _ _ _ _ hp h.andE₁) h.andE₂

#print axioms isotropic
#print axioms to_dual
#print axioms from_dual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplit

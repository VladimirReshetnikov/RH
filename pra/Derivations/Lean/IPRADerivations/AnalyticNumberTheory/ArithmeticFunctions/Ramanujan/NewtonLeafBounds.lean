import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonFactorCap
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonPositiveLeaves

/-! # A bounded family of positive Newton tests

Separate the cutoff on degrees from the cutoff on testing vectors.
For a split degree, test each elementary factor against the lower
complementary row using a single extra factor in the probe. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing (cap times subst_times)
open LeanProofs.IPRA.Combinatorics.SplitDegrees (bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e A k C m a r j i s : PTm n}

def probes (N m C : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift C)) ⟶ leaves (Syn.shift N) (Syn.shift m) (var 0) ⟶
    test (Syn.shift N) (var 0) (projected (Syn.shift N) (Syn.shift m)))
ipra_subst probes [Syn.subst_shift,Syn.shift_subst,subst_leaves,subst_test,subst_projected]

def through (N k C : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift k)) ⟶ le one (var 0) ⟶
    probes (Syn.shift N) (var 0) (Syn.shift C))
ipra_subst through [Syn.subst_shift,Syn.shift_subst,subst_probes]

theorem through_zero (N C : PTm n) : Γ ⊢[PRAAx] through N zero C := by
  unfold through
  ipra_enter [hi,hm] using [subst_probes]
  exact lt_zero_absurd _ (le_trans hm (Order.le_of_lt_succ hi))

theorem through_at (h : Γ ⊢[PRAAx] through N k C) (hm : Γ ⊢[PRAAx] le one m)
    (hm' : Γ ⊢[PRAAx] le m k) (ha : Γ ⊢[PRAAx] le a C) (hl : Γ ⊢[PRAAx] leaves N m a) :
    Γ ⊢[PRAAx] test N a (projected N m) := by
  have dm := Order.lt_succ_of_le hm'
  have da := Order.lt_succ_of_le ha
  have p : Γ ⊢[PRAAx] probes N m C := by
    ipra_elim h at m with [dm,hm] using [through,subst_probes]
  ipra_elim p at a with [da,hl] using [probes,subst_leaves,subst_test,subst_projected]

theorem complement (hn : Γ ⊢[PRAAx] le two N) (hk : Γ ⊢[PRAAx] le k e)
    (h : Γ ⊢[PRAAx] through N k (cap N (bound N e) A (succ r)))
    (ha : Γ ⊢[PRAAx] le a (cap N (bound N e) A r)) (hl : Γ ⊢[PRAAx] leaves N (succ k) a)
    (hj : Γ ⊢[PRAAx] lt j k) (deg : Γ ⊢[PRAAx] one + two*i + s ≐ j) :
    Γ ⊢[PRAAx] test N (times N a (leaf N i s)) (projected N (monus k j)) := by
  have p := bounds deg
  have lim := le_trans (le_of_lt hj) hk
  have room := times_leaf_le_succ ha (le_trans (le_of_lt p.andE₁) lim)
    (le_trans (le_of_lt p.andE₂) lim)
  refine through_at h (Common.one_le_monus_of_lt j k hj) (Common.monus_le_self k j) room ?_
  unfold leaves leafRow
  ipra_bind b _hb, u _hu with [hn,hl,hj,deg] using [subst_leaves,subst_times,subst_leaf,subst_test]
  refine .impI ?_
  ipra_branch other with [hn,hl,hj,deg]
  exact leaves_pair hn hl hj deg other

#print axioms through_zero
#print axioms through_at
#print axioms complement

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

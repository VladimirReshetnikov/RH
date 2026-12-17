import IPRADerivations.Combinatorics.WeightedTests.MatrixCodePermutation
import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeRows

/-! # The relative rank transports vectors at both moduli

Read the two components of the ranked code at each slot. The
multiplication law applies to both components at the same rank. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open Slots
open ResiduePivot.Coded (subst_act)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q p d f a b v i j g h : PTm n}

def firstAction := firstRows lookup
def secondAction := secondRows lookup

theorem first_transport_at (v : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hh : Γ ⊢[PRAAx] lt h (total q p d f))
    (hj : Γ ⊢[PRAAx] lt j f) :
    let u := args q p d f
    let action := fun i => valAt firstAction q d i j (space q d u)
    Γ ⊢[PRAAx] action g (action (inst2 (permutation true) h (pairT g u)) v) ≐ action h v := by
  intro u action
  have pos := le_trans Common.one_le_two hq
  have read := fun i v => firstRows_value lookup p d f i j v pos (Γ := Γ)
  refine (valAt_congr _ _ _ _ _ _ (read _ _)).eqTrans
    ((read _ _).eqTrans (Prf.eqTrans ?_ (read _ _).eqSymm))
  ipra_rw [lookup_relative hq hp hg hh,lookup_at _ _ _ _ g,lookup_at _ _ _ _ h]
    using [subst_act,Tuple.subst_get,subst_left]
  exact (relative_both v hq hp (code_valid hg) (code_valid hh) hj).andE₁

theorem first_transports (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let u := args q p d f
    Γ ⊢[PRAAx] transports (permutation true) firstAction firstAction (total q p d f)
      q d f u (space q d u) := by
  have id := firstRows_neutral hq hp (lookup_zero d f hq hp)
  dsimp only
  unfold transports transportsRow transportsPair transportsSlot
  ipra_enter [hg,hh,hj,hv] with [hq,hp,id] using
    [subst_neutral,subst_transportAt,subst_space,subst_args,subst_total,pw]
  exact .andI (first_transport_at _ hq hp hg hh hj)
    (valAt_congr _ _ _ _ _ _ (neutral_at id hj hv))

theorem second_transport_at (v : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hh : Γ ⊢[PRAAx] lt h (total q p d f))
    (hj : Γ ⊢[PRAAx] lt j f) :
    let u := args q p d f
    let action := fun i => valAt secondAction p d i j (space p d u)
    Γ ⊢[PRAAx] action g (action (inst2 (permutation true) h (pairT g u)) v) ≐ action h v := by
  intro u action
  have pos := le_trans Common.one_le_two hp
  have read := fun i v => secondRows_value lookup q d f i j v pos (Γ := Γ)
  refine (valAt_congr _ _ _ _ _ _ (read _ _)).eqTrans
    ((read _ _).eqTrans (Prf.eqTrans ?_ (read _ _).eqSymm))
  ipra_rw [lookup_relative hq hp hg hh,lookup_at _ _ _ _ g,lookup_at _ _ _ _ h]
    using [subst_act,Tuple.subst_get,subst_right]
  exact (relative_both v hq hp (code_valid hg) (code_valid hh) hj).andE₂

theorem second_transports (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let u := args q p d f
    Γ ⊢[PRAAx] transports (permutation true) secondAction secondAction (total q p d f)
      p d f u (space p d u) := by
  have id := secondRows_neutral hq hp (lookup_zero d f hq hp)
  dsimp only
  unfold transports transportsRow transportsPair transportsSlot
  ipra_enter [hg,hh,hj,hv] with [hq,hp,id] using
    [subst_neutral,subst_transportAt,subst_space,subst_args,subst_total,pw]
  exact .andI (second_transport_at _ hq hp hg hh hj)
    (valAt_congr _ _ _ _ _ _ (neutral_at id hj hv))

#print axioms first_transports
#print axioms second_transports

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

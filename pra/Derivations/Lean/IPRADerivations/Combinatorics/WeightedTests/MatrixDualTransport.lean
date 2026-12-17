import IPRADerivations.Combinatorics.WeightedTests.MatrixDualSearch

/-! # Transport of dual vectors follows from transport of the original vectors

Test one coordinate of the proposed dual vector by pairing it with
the image of a basis preimage. This avoids a second table of group
multiplication identities for the dual action. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open ResiduePivot (dot dot_basis dot_comm digit digit_ext matVec_lt subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A D E p : PTm 2} {G q d f z u g h s j i v : PTm n}

private def unitSlots (A : PTm 2) (q d f z g : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    unitAt A (Syn.shift q) (Syn.shift d) (Syn.shift z) (Syn.shift g) (var 0))

ipra_subst unitSlots [Syn.shift_subst,Syn.subst_shift,subst_unitAt]

theorem unit_at (h : Γ ⊢[PRAAx] units A G q d f z)
    (hg : Γ ⊢[PRAAx] lt g G) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] unitAt A q d z g j := by
  change Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift G) ⟶
    unitSlots A (Syn.shift q) (Syn.shift d) (Syn.shift f) (Syn.shift z) (var 0)) at h
  have row : Γ ⊢[PRAAx] unitSlots A q d f z g := by
    ipra_elim h at g with [hg] using [subst_unitSlots]
  ipra_elim row at j with [hj] using [unitSlots,subst_unitAt]

def coordinate (A : PTm 2) (q d z h j i : PTm n) :=
  inst2 (dualRows A) i (atRow h j (space q d z))

ipra_subst coordinate [subst_inst2,subst_atRow,subst_space]

theorem coordinate_bound (hq : Γ ⊢[PRAAx] le two q)
    (a : Γ ⊢[PRAAx] unitAt A q d (space q d z) h j) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] lt (coordinate A q d z h j i) (pw q d) := by
  unfold coordinate
  ipra_rw [dualRows_at A q d z h j i]
  exact (LeanProofs.IPRA.Analysis.FiniteInjectionInverse.preimage_spec _ _ _ _
    (ResiduePivot.packed_range A _ _ (le_trans Common.one_le_two hq)) a
      (ResiduePivot.basis_lt hq hi)).andE₁

private theorem read_coordinate (y : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (a : Γ ⊢[PRAAx] unitAt A q d (space q d z) h j) (hi : Γ ⊢[PRAAx] lt i d) :
    let x := coordinate A q d z h j i
    Γ ⊢[PRAAx] rem (dot q d (valAt A q d h j (space q d z) x) y) q ≐ digit q y i := by
  intro x
  have e : Γ ⊢[PRAAx] valAt A q d h j (space q d z) x ≐ pw q i := solve_at hq a hi
  ipra_rw [e] using [rem,ResiduePivot.subst_dot]
  exact (congrAp2 remF (dot_basis y hq hi) (.eqRefl _)).eqTrans
    (Division.rem_idempotent (Common.pos_of_two_le hq))

theorem dual_digit (hq : Γ ⊢[PRAAx] le two q)
    (allA : Γ ⊢[PRAAx] units A G q d f (space q d z))
    (adj : Γ ⊢[PRAAx] adjointOn D E G q d f (space q d z))
    (hg : Γ ⊢[PRAAx] lt g G) (hs : Γ ⊢[PRAAx] lt s G) (hh : Γ ⊢[PRAAx] lt h G)
    (hj : Γ ⊢[PRAAx] lt j f) (hi : Γ ⊢[PRAAx] lt i d) (hv : Γ ⊢[PRAAx] lt v (pw q d)) :
    let w := space q d z
    let x := coordinate A q d z h j i
    (Γ ⊢[PRAAx] valAt D q d g j w (valAt A q d s j w x) ≐ valAt A q d h j w x) →
    (Γ ⊢[PRAAx] digit q (valAt E q d g j w (valAt (dualRows A) q d s j w v)) i ≐
      digit q (valAt (dualRows A) q d h j w v) i) := by
  intro w x mul
  have pos := le_trans Common.one_le_two hq
  have dual := computed_adjoint hq allA
  have a := unit_at allA hh hj
  have save := preserves_pairing (valAt A q d s j w x) pos adj hg hj
    (matVec_lt (dualRows A) d v (atRow s j w) pos)
  ipra_rw [mul] at save using [rem,ResiduePivot.subst_dot]
  refine (read_coordinate _ hq a hi).eqSymm.eqTrans (save.eqTrans ?_)
  exact (preserves_pairing x pos dual hs hj hv).eqTrans
    ((preserves_pairing x pos dual hh hj hv).eqSymm.eqTrans (read_coordinate _ hq a hi))

def composes (A D : PTm 2) (q d z g s h j : PTm n) :=
  let w := Syn.shift z
  let act := fun R a x => valAt R (Syn.shift q) (Syn.shift d) (Syn.shift a) (Syn.shift j) w x
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift d)) ⟶ act D g (act A s (var 0)) ≐ act A h (var 0))

ipra_subst composes [Syn.shift_subst,Syn.subst_shift,pw,subst_valAt]

private theorem compose_at (mul : Γ ⊢[PRAAx] composes A D q d z g s h j) (hv : Γ ⊢[PRAAx] lt v (pw q d)) :
    Γ ⊢[PRAAx] valAt D q d g j z (valAt A q d s j z v) ≐ valAt A q d h j z v := by
  ipra_elim mul at v with [hv] using [composes,subst_valAt,pw]

theorem dual_compose (hq : Γ ⊢[PRAAx] le two q)
    (allA : Γ ⊢[PRAAx] units A G q d f (space q d z))
    (adj : Γ ⊢[PRAAx] adjointOn D E G q d f (space q d z))
    (hg : Γ ⊢[PRAAx] lt g G) (hs : Γ ⊢[PRAAx] lt s G) (hh : Γ ⊢[PRAAx] lt h G)
    (hj : Γ ⊢[PRAAx] lt j f) (hv : Γ ⊢[PRAAx] lt v (pw q d))
    (mul : Γ ⊢[PRAAx] composes A D q d (space q d z) g s h j) :
    let w := space q d z
    Γ ⊢[PRAAx] valAt E q d g j w (valAt (dualRows A) q d s j w v) ≐
      valAt (dualRows A) q d h j w v := by
  have pos := le_trans Common.one_le_two hq
  refine digit_ext pos (matVec_lt _ _ _ _ pos) (matVec_lt _ _ _ _ pos) ?_
  ipra_enter [hi] with [hq,allA,adj,hg,hs,hh,hj,hv,mul] using
    [subst_units,subst_adjointOn,subst_composes,subst_space,subst_digit,subst_valAt,pw]
  refine dual_digit hq allA adj hg hs hh hj hi hv ?_
  have hx := coordinate_bound hq (unit_at allA hh hj) hi
  exact compose_at mul hx

#print axioms dual_digit
#print axioms dual_compose

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

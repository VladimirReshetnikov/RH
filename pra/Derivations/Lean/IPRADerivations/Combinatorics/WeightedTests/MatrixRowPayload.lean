import IPRADerivations.Combinatorics.WeightedTests.MatrixRegularAction

/-! # Carry an extra parameter alongside a table of slot matrices

The extra parameter may describe the initial vectors. The original
table can ignore it and retain the same action and relative indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open ResiduePivot (digit_ext matVec_lt matVec_at subst_dot subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p A D : PTm 2} {G q d f u z g h j v : PTm n}

def extendRows (A : PTm 2) : PTm 2 :=
  let x := var 1
  let w := sndT (sndT x)
  let data := space (fstT w) (fstT (sndT w)) (fstT (sndT (sndT w)))
  inst2 A (var 0) (atRow (fstT x) (fstT (sndT x)) data)

theorem extendRows_at (A : PTm 2) (q d g j z extra i : PTm n) :
    Γ ⊢[PRAAx] inst2 (extendRows A) i (atRow g j (space q d (pairT z extra))) ≐
      inst2 A i (atRow g j (space q d z)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,atRow g j (space q d (pairT z extra))] (extendRows A) ≐ _
  simp only [extendRows,subst_inst2,subst_atRow,subst_space,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold atRow space
  ipra_pair_simp using [subst_inst2,subst_pairT]

theorem extended_value (A : PTm 2) (d g j z extra v : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] valAt (extendRows A) q d g j (space q d (pairT z extra)) v ≐
      valAt A q d g j (space q d z) v := by
  refine digit_ext hq (matVec_lt _ _ _ _ hq) (matVec_lt _ _ _ _ hq) ?_
  ipra_enter [hi] with [hq] using [subst_digit,subst_valAt,subst_space]
  refine (matVec_at _ _ _ hq hi).eqTrans (Prf.eqTrans ?_ (matVec_at _ _ _ hq hi).eqSymm)
  ipra_rw [extendRows_at] using [subst_dot]

theorem extended_neutral (extra : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (id : Γ ⊢[PRAAx] neutral A q d f (space q d z)) :
    Γ ⊢[PRAAx] neutral (extendRows A) q d f (space q d (pairT z extra)) := by
  unfold neutral neutralAt
  ipra_enter [hj,hv] with [hq,id] using [subst_neutral,subst_valAt,subst_space,pw]
  exact (extended_value _ _ _ _ _ _ _ hq).eqTrans (neutral_at id hj hv)

theorem extended_transport_at (extra : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (tr : Γ ⊢[PRAAx] transports p A D G q d f u (space q d z))
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) (hj : Γ ⊢[PRAAx] lt j f)
    (hv : Γ ⊢[PRAAx] lt v (pw q d)) :
    Γ ⊢[PRAAx] transportAt p (extendRows A) (extendRows D) q d u (space q d (pairT z extra)) g h j v := by
  have step := transports_at tr hg hh hj hv
  have change := fun a => extended_value A d a j z extra v hq
  have applyD := fun a => (extended_value D d g j z extra _ hq).eqTrans
    (valAt_congr D q d g j (space q d z) (change a))
  exact .andI
    ((applyD _).eqTrans (step.andE₁.eqTrans (change h).eqSymm))
    ((applyD zero).eqTrans (step.andE₂.eqTrans (change g).eqSymm))

theorem extended_transports (extra : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (tr : Γ ⊢[PRAAx] transports p A D G q d f u (space q d z)) :
    Γ ⊢[PRAAx] transports p (extendRows A) (extendRows D) G q d f u (space q d (pairT z extra)) := by
  unfold transports transportsRow transportsPair transportsSlot
  ipra_enter [hg,hh,hj,hv] with [hq,tr] using [subst_transports,subst_transportAt,subst_space,pw]
  exact extended_transport_at _ hq tr hg hh hj hv

#print axioms extended_value
#print axioms extended_neutral
#print axioms extended_transports

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitTransport

/-! # Transport from any initial matrix at a slot

Read B at the origin and replace A(g) by A(g) B(0). The initial
matrix can depend on the slot and need not be invertible. Both
transport identities hold with the original action on the left. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open ResiduePivot (dot_comm dot_transpose transpose subst_dot matVec matVec_lt
  matVec_at subst_matVec digit_ext subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p A D : PTm 2} {G q d f u z g h j : PTm n}

def seedRows (A B : PTm 2) : PTm 2 :=
  let jz := sndT (var 1)
  let w := sndT jz
  let q := fstT w
  let d := fstT (sndT w)
  matVec (transpose B) q d (inst2 A (var 0) (var 1)) (space q d (pairT zero jz))

theorem seedRows_at (A B : PTm 2) (i g j q d z : PTm n) :
    let w := space q d z
    Γ ⊢[PRAAx] inst2 (seedRows A B) i (atRow g j w) ≐
      matVec (transpose B) q d (inst2 A i (atRow g j w)) (space q d (atRow zero j w)) := by
  intro w
  unfold w
  ipra_eval [seedRows,atRow,space,subst_matVec,subst_inst2]

theorem seed_value (A B : PTm 2) (g j d z v : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let w := space q d z
    Γ ⊢[PRAAx] valAt (seedRows A B) q d g j w v ≐
      valAt A q d g j w (valAt B q d zero j w v) := by
  intro w
  unfold valAt w
  refine digit_ext hq (matVec_lt _ _ _ _ hq) (matVec_lt _ _ _ _ hq) ?_
  ipra_enter [hi] with [hq] using [subst_digit,subst_matVec,subst_atRow,subst_space]
  refine (matVec_at _ _ _ hq hi).eqTrans (Prf.eqTrans ?_ (matVec_at _ _ _ hq hi).eqSymm)
  ipra_rw [seedRows_at A B _ _ _ _ _ _,dot_comm] using [subst_dot]
  exact (dot_transpose B _ _ _ _ hq).eqSymm

theorem seed_transport_at (B : PTm 2) (v : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (tr : Γ ⊢[PRAAx] transports p A D G q d f u (space q d z))
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] transportAt p (seedRows A B) D q d u (space q d z) g h j v := by
  let w := space q d z
  have step := transports_at tr hg hh hj (matVec_lt B d v (atRow zero j w) hq)
  have change := fun a => seed_value A B a j d z v hq (Γ := Γ)
  exact .andI
    ((valAt_congr D q d g j w (change _)).eqTrans (step.andE₁.eqTrans (change h).eqSymm))
    ((valAt_congr D q d g j w (change zero)).eqTrans (step.andE₂.eqTrans (change g).eqSymm))

theorem seed_transports (B : PTm 2) (hq : Γ ⊢[PRAAx] le one q)
    (tr : Γ ⊢[PRAAx] transports p A D G q d f u (space q d z)) :
    Γ ⊢[PRAAx] transports p (seedRows A B) D G q d f u (space q d z) := by
  unfold transports transportsRow transportsPair transportsSlot
  ipra_enter [hg,hh,hj,_hv] with [hq,tr] using [subst_transports,subst_transportAt,subst_space,pw]
  exact seed_transport_at B _ hq tr hg hh hj

#print axioms seed_value
#print axioms seed_transports

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

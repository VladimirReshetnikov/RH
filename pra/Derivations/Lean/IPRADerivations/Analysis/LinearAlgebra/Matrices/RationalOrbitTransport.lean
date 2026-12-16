import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentLaws

/-! # Equality tests under transport of packed vectors

At each slot the same matrix takes the relative translate and the origin
to the two sampled values. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def transportAt (p A D : PTm 2) (q d u z g h j v : PTm n) :=
  (valAt D q d g j z (valAt A q d (inst2 p h (pairT g u)) j z v) ≐ valAt A q d h j z v) ⋏
  (valAt D q d g j z (valAt A q d zero j z v) ≐ valAt A q d g j z v)

def transportsSlot (p A D : PTm 2) (q d u z g h j : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift d)) ⟶ transportAt p A D (Syn.shift q) (Syn.shift d)
    (Syn.shift u) (Syn.shift z) (Syn.shift g) (Syn.shift h) (Syn.shift j) (var 0))

def transportsPair (p A D : PTm 2) (q d f u z g h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ transportsSlot p A D (Syn.shift q) (Syn.shift d)
    (Syn.shift u) (Syn.shift z) (Syn.shift g) (Syn.shift h) (var 0))

def transportsRow (p A D : PTm 2) (G q d f u z g : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ transportsPair p A D (Syn.shift q) (Syn.shift d)
    (Syn.shift f) (Syn.shift u) (Syn.shift z) (Syn.shift g) (var 0))

def transports (p A D : PTm 2) (G q d f u z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ transportsRow p A D (Syn.shift G) (Syn.shift q)
    (Syn.shift d) (Syn.shift f) (Syn.shift u) (Syn.shift z) (var 0))

ipra_subst transportAt
ipra_subst transportsSlot [Syn.subst_shift,Syn.shift_subst]
ipra_subst transportsPair [Syn.subst_shift,Syn.shift_subst]
ipra_subst transportsRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst transports [Syn.subst_shift,Syn.shift_subst]

variable {p A D : PTm 2} {G q d f u z g h j v x y : PTm n}

theorem transports_at (a : Γ ⊢[PRAAx] transports p A D G q d f u z)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) (hj : Γ ⊢[PRAAx] lt j f)
    (hv : Γ ⊢[PRAAx] lt v (pw q d)) :
    Γ ⊢[PRAAx] transportAt p A D q d u z g h j v := by
  have row : Γ ⊢[PRAAx] transportsRow p A D G q d f u z g := by
    ipra_elim a at g with [hg] using [transports,subst_transportsRow]
  have pair : Γ ⊢[PRAAx] transportsPair p A D q d f u z g h := by
    ipra_elim row at h with [hh] using [transportsRow,subst_transportsPair]
  have slot : Γ ⊢[PRAAx] transportsSlot p A D q d u z g h j := by
    ipra_elim pair at j with [hj] using [transportsPair,subst_transportsSlot]
  ipra_elim slot at v with [hv] using [transportsSlot,subst_transportAt]

theorem valAt_congr (R : PTm 2) (q d g j z : PTm n) (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] valAt R q d g j z x ≐ valAt R q d g j z y := by
  ipra_rw [e] using [subst_valAt]

#print axioms transports_at

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

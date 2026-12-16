import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentPairing

/-! # Invariance of the orbit pairing from a relative matrix identity -/

set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open ResiduePivot (dot subst_dot pairing orbitData readings preserves preservesAt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit (evaluate subst_evaluate)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p A B : PTm 2} {q d M x y j z G f u : PTm n}

def value (A B : PTm 2) (q d g h j z x y : PTm n) :=
  rem (dot q d (valAt A q d g j z x) (valAt B q d h j z y)) q

ipra_subst value

def relativeRow (p A B : PTm 2) (G q d u j z x y g : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    value A B (Syn.shift q) (Syn.shift d) zero
      (inst2 p (var 0) (pairT (Syn.shift g) (Syn.shift u))) (Syn.shift j)
      (Syn.shift z) (Syn.shift x) (Syn.shift y) ≐
    value A B (Syn.shift q) (Syn.shift d) (Syn.shift g) (var 0) (Syn.shift j)
      (Syn.shift z) (Syn.shift x) (Syn.shift y))

def relative (p A B : PTm 2) (G q d u j z x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ relativeRow p A B (Syn.shift G) (Syn.shift q)
    (Syn.shift d) (Syn.shift u) (Syn.shift j) (Syn.shift z) (Syn.shift x) (Syn.shift y) (var 0))

def invariantAt (p A B : PTm 2) (G q d u j z x : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift d)) ⟶ relative p A B (Syn.shift G)
    (Syn.shift q) (Syn.shift d) (Syn.shift u) (Syn.shift j) (Syn.shift z) (Syn.shift x) (var 0))

def invariant (p A B : PTm 2) (G q d u j z : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift d)) ⟶ invariantAt p A B (Syn.shift G)
    (Syn.shift q) (Syn.shift d) (Syn.shift u) (Syn.shift j) (Syn.shift z) (var 0))

ipra_subst relativeRow [Syn.shift_subst,Syn.subst_shift]
ipra_subst relative [Syn.shift_subst,Syn.subst_shift]
ipra_subst invariantAt [Syn.shift_subst,Syn.subst_shift]
ipra_subst invariant [Syn.shift_subst,Syn.subst_shift]

theorem relative_at (h : Γ ⊢[PRAAx] invariant p A B G q d u j z)
    (hx : Γ ⊢[PRAAx] lt x (pw q d)) (hy : Γ ⊢[PRAAx] lt y (pw q d)) :
    Γ ⊢[PRAAx] relative p A B G q d u j z x y := by
  have row : Γ ⊢[PRAAx] invariantAt p A B G q d u j z x := by
    ipra_elim h at x with [hx] using [invariant,subst_invariantAt]
  ipra_elim row at y with [hy] using [invariantAt,subst_relative]

theorem relative_entry {g h : PTm n} (r : Γ ⊢[PRAAx] relative p A B G q d u j z x y)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) :
    Γ ⊢[PRAAx] value A B q d zero (inst2 p h (pairT g u)) j z x y ≐
      value A B q d g h j z x y := by
  have row : Γ ⊢[PRAAx] relativeRow p A B G q d u j z x y g := by
    ipra_elim r at g with [hg] using [relative,subst_relativeRow]
  ipra_elim row at h with [hh] using [relativeRow,subst_value,subst_inst2,subst_pairT]

theorem orbit_of_relative (t k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hx : Γ ⊢[PRAAx] lt x M) (hy : Γ ⊢[PRAAx] lt y M)
    (px : Γ ⊢[PRAAx] le one x) (py : Γ ⊢[PRAAx] le one y)
    (h : Γ ⊢[PRAAx] relative p A B G q d u j z x y) :
    Γ ⊢[PRAAx] orbitData p (orbit (table A B) primal) (orbit (table A B) dual) G q d u
      (request x y k j M (state q d M z) t) := by
  refine .andI ?_ ?_
  · unfold readings
    ipra_enter [_hs] with [hq,hx,hy,px,py] using
      [subst_inst2,subst_request,subst_state,ResiduePivot.subst_dualReading]
    exact live_readings _ _ _ _ _ _ _ _ hq hx hy px py
  · unfold preserves preservesAt
    ipra_enter [hg,hh] with [hq,hx,hy,h] using
      [subst_inst2,subst_pairT,subst_request,subst_state,subst_evaluate,subst_relative]
    have e := relative_entry h hg hh
    unfold evaluate
    refine (pair_value A B _ _ _ _ _ _ _ hq hx hy).eqTrans ?_
    exact e.eqTrans (pair_value A B _ _ _ _ _ _ _ hq hx hy).eqSymm

#print axioms relative_at
#print axioms orbit_of_relative

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

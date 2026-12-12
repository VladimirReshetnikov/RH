import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCapacity

/-! Assign each marked vector in rank i+1 to its designated slot
in rank i. Look up the isometry class of the candidate stored in
that slot. Only the orientation changes the reverse label, so one
slot suffices for all orientations. The geometric content still
required of the slot is that its lattice realizes the actual
orthogonal complement in the split chart. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborAtlas (live owner mark subst_owner subst_mark)
open SpreadNeighborIsometryList (element selected)
open SpreadNeighborIsometrySearch (witness)
open SpreadNeighborLattice (isometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slot (A : Program) (d y : PTm n) := owner d*A.capacity y + mark d

def redirect (A : Program) : PTm 2 :=
  let y := sndT (var 1)
  A.indexAt (fstT (var 1)*A.capacity y + var 0) (inst1 previous y)

def connect (A : Program) : Program := {A with base := {A.base with complement := A.redirect}}
def descend (A : Program) (seed : PTm 1) := (A.sized seed).connect

ipra_subst slot [subst_owner,subst_mark,subst_capacity]

theorem redirect_at (A : Program) (d y : PTm n) :
    Γ ⊢[PRAAx] inst2 A.connect.install.base.complement d y ≐ A.indexAt (A.slot d y) (inst1 previous y) := by
  change Γ ⊢[PRAAx] inst2 (assignment A.redirect) d y ≐ _
  rw [assign_at]
  change Γ ⊢[PRAAx] Syn.subst ![mark d,pairT (owner d) y] A.redirect ≐ _
  simp only [redirect,slot,subst_indexAt,subst_inst1,subst_capacity,subst_sndT,subst_fstT,
    PTm.subst_mul,PTm.subst_add,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair] using [subst_indexAt,subst_inst1,subst_capacity]

theorem redirect_previous (A : Program) (d i x : PTm n) :
    Γ ⊢[PRAAx] inst2 A.connect.install.base.complement d (pairT (succ i) x) ≐
      A.indexAt (A.slot d (pairT (succ i) x)) (pairT i x) := by
  refine (redirect_at _ _ _).eqTrans ?_
  ipra_rw [previous_at] using [subst_indexAt]

variable {A : Program} {seed : PTm 1} {d x i y : PTm n}

theorem slot_bound (h : Γ ⊢[PRAAx] live A.connect.install.atlas.atlas d y) :
    Γ ⊢[PRAAx] lt (A.slot d y) (inst1 A.counts y*A.capacity y) := by
  have e : Γ ⊢[PRAAx] lt (owner d) (inst1 A.compact.counts y) := h.andE₁
  have a := lt_of_lt_of_le (small e) (classes_bound A y)
  have b := lt_of_lt_of_le h.andE₂.andE₁ (marks_bound A (owner d) y)
  unfold slot
  ipra_le 𝔞 (A.capacity y)*sl a + sl b

theorem fits (ht : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x))
    (h : Γ ⊢[PRAAx] live (A.descend seed).install.atlas.atlas d (pairT (succ i) x)) :
    Γ ⊢[PRAAx] lt ((A.sized seed).slot d (pairT (succ i) x))
      (inst1 (A.sized seed).counts (pairT i x)) :=
  lt_congr (.eqRefl _) (available A seed ht).eqSymm (slot_bound (A := A.sized seed) h)

theorem assigned (ht : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x))
    (f : Γ ⊢[PRAAx] (A.sized seed).level (pairT i x))
    (h : Γ ⊢[PRAAx] live (A.descend seed).install.atlas.atlas d (pairT (succ i) x)) :
    let y := pairT (succ i) x
    let j := inst2 (A.descend seed).install.base.complement d y
    let B := A.sized seed
    Γ ⊢[PRAAx] lt j (inst1 (A.descend seed).install.counts (pairT i x)) ⋏
      B.related (pairT i x) (B.reprAt j (pairT i x)) (B.slot d y) := by
  intro y j B
  have q := represented f (fits (A := A) (seed := seed) ht h)
  have e : Γ ⊢[PRAAx] j ≐ B.indexAt (B.slot d y) (pairT i x) := redirect_previous _ _ _ _
  refine .andI (lt_congr e.eqSymm (Prf.eqRefl _) ?_) ?_
  · change Γ ⊢[PRAAx] lt _ (inst1 B.compact.counts (pairT i x))
    rw [count_at]
    exact q.andE₁
  · ipra_rw [e] using [subst_related,subst_reprAt]
    exact q.andE₂

#print axioms fits
#print axioms assigned

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

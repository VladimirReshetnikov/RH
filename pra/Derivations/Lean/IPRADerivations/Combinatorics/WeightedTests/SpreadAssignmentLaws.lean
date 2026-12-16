import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentTable
import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentAction

/-! # From matrix actions to assignment table laws

The two sorts of labels can be tested separately. On the dual branch
the matrix output is paired with a fixed tag, which preserves equality
tests. One common scale bounds both sorts of entries. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open ResiduePivot (dualCode subst_dualCode matVec_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def moveAt (p A : PTm 2) (q d u z g h j v : PTm n) :=
  eqb (valAt A q d h j z v) (valAt A q d g j z v) ≐
    eqb (valAt A q d (inst2 p h (pairT g u)) j z v) (valAt A q d zero j z v)

def movesSlot (p A : PTm 2) (q d u z g h j : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift d)) ⟶ moveAt p A (Syn.shift q) (Syn.shift d)
    (Syn.shift u) (Syn.shift z) (Syn.shift g) (Syn.shift h) (Syn.shift j) (var 0))

def movesPair (p A : PTm 2) (q d f u z g h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ movesSlot p A (Syn.shift q) (Syn.shift d)
    (Syn.shift u) (Syn.shift z) (Syn.shift g) (Syn.shift h) (var 0))

def movesRow (p A : PTm 2) (G q d f u z g : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ movesPair p A (Syn.shift q) (Syn.shift d)
    (Syn.shift f) (Syn.shift u) (Syn.shift z) (Syn.shift g) (var 0))

def moves (p A : PTm 2) (G q d f u z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ movesRow p A (Syn.shift G) (Syn.shift q)
    (Syn.shift d) (Syn.shift f) (Syn.shift u) (Syn.shift z) (var 0))

ipra_subst moveAt
ipra_subst movesSlot [Syn.subst_shift,Syn.shift_subst]
ipra_subst movesPair [Syn.subst_shift,Syn.shift_subst]
ipra_subst movesRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst moves [Syn.subst_shift,Syn.shift_subst]

variable {p A B : PTm 2} {G q d M f u z g h j v c : PTm n}

theorem moves_at (a : Γ ⊢[PRAAx] moves p A G q d f u z)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) (hj : Γ ⊢[PRAAx] lt j f)
    (hv : Γ ⊢[PRAAx] lt v (pw q d)) :
    Γ ⊢[PRAAx] moveAt p A q d u z g h j v := by
  have row : Γ ⊢[PRAAx] movesRow p A G q d f u z g := by
    ipra_elim a at g with [hg] using [moves,subst_movesRow]
  have pair : Γ ⊢[PRAAx] movesPair p A q d f u z g h := by
    ipra_elim row at h with [hh] using [movesRow,subst_movesPair]
  have slot : Γ ⊢[PRAAx] movesSlot p A q d u z g h j := by
    ipra_elim pair at j with [hj] using [movesPair,subst_movesSlot]
  ipra_elim slot at v with [hv] using [movesSlot,subst_moveAt]

def tableScale : PTm 2 :=
  let q := fstT (var 1)
  let d := fstT (sndT (var 1))
  succ (dualCode q d (pw q d))

theorem tableScale_at (q d M z : PTm n) :
    Γ ⊢[PRAAx] inst2 tableScale zero (state q d M z) ≐ succ (dualCode q d (pw q d)) := by
  ipra_eval [tableScale,state,subst_dualCode]

theorem tableScale_pos (q d M z : PTm n) :
    Γ ⊢[PRAAx] le one (inst2 tableScale zero (state q d M z)) :=
  le_congr (.eqRefl _) (tableScale_at q d M z).eqSymm (Common.one_le_succ _)

theorem eqb_dualCode (q d x y : PTm n) :
    Γ ⊢[PRAAx] eqb (dualCode q d x) (dualCode q d y) ≐ eqb x y := by
  ipra_rcases eq_or_ne x y as e | ne
  · exact (eqb_of_eq (Common.congrPairT e (.eqRefl _))).eqTrans (eqb_of_eq e).eqSymm
  · refine (eqb_of_ne ?_).eqTrans (eqb_of_ne ne).eqSymm
    exact .impI (ne.wk.impE (pair_components Prf.hyp0).andE₁)

theorem table_law (hq : Γ ⊢[PRAAx] le one q) (hM : Γ ⊢[PRAAx] le one M)
    (cap : Γ ⊢[PRAAx] le M (pw q d))
    (ma : Γ ⊢[PRAAx] moves p A G q d f u z) (mb : Γ ⊢[PRAAx] moves p B G q d f u z)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) (hj : Γ ⊢[PRAAx] lt j f)
    (hc : Γ ⊢[PRAAx] lt c (radix M)) :
    Γ ⊢[PRAAx] law p (table A B) (inst2 tableScale zero (state q d M z)) u (state q d M z) g h j c := by
  simp only [law]
  ipra_rw [tableScale_at] using [subst_inst2,subst_state]
  ipra_rcases lt_or_le c M as left | right with [hq,hM,cap,ma,mb,hg,hh,hj,hc]
  · ipra_rw* [table_left A B _ j z q d left] using [subst_state,subst_inst2]
    refine .andI (Common.lt_succ_of_le ?_) (moves_at ma hg hh hj (lt_of_lt_of_le left cap))
    exact le_trans (le_of_lt (matVec_lt _ _ _ _ hq)) (le_add_left _ _)
  · have hp := le_trans (le_of_lt (Common.pred_lt (Common.pos_of_one_le hM))) right
    have cut : le M c :: Γ ⊢[PRAAx] lt (monus c (pred M)) M := by
      unfold radix at hc
      ipra_le! with [eq_add_of_le hp,hc]
    ipra_rw* [table_right A B _ j z q d right,eqb_dualCode] using
      [subst_state,subst_inst2,subst_dualCode,subst_valAt]
    refine .andI (Common.lt_succ_of_le ?_) (moves_at mb hg hh hj (lt_of_lt_of_le cut cap))
    exact pairT_mono (le_of_lt (matVec_lt _ _ _ _ hq)) (le_refl _)

theorem table_laws (hq : Γ ⊢[PRAAx] le one q) (hM : Γ ⊢[PRAAx] le one M)
    (cap : Γ ⊢[PRAAx] le M (pw q d))
    (ma : Γ ⊢[PRAAx] moves p A G q d f u z) (mb : Γ ⊢[PRAAx] moves p B G q d f u z) :
    Γ ⊢[PRAAx] laws p (table A B) G (radix M) f (inst2 tableScale zero (state q d M z)) u (state q d M z) := by
  unfold laws lawsRow lawsPair lawsSlot
  ipra_enter [hg,hh,hj,hc,_pos] with [hq,hM,cap,ma,mb] using
    [subst_moves,subst_radix,subst_inst2,subst_state,subst_law]
  exact table_law hq hM cap ma mb hg hh hj hc

#print axioms tableScale_pos
#print axioms table_laws

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

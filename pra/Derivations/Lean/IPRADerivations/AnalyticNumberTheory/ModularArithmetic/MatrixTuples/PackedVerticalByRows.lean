import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedVerticalEntries

/-! # Verifying a vertical concatenation on its two row ranges -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m t d i j A F V : PTm n}

def matchesRow (p N m d A F i l : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    entry (Syn.shift p) (Syn.shift N) (Syn.shift A) (Syn.shift i) (var 0) ≐
    entry (Syn.shift p) (Syn.shift m) (Syn.shift F) (Syn.shift l) (var 0))

def matchesRows (p N m d A F start : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    matchesRow (Syn.shift p) (Syn.shift N) (Syn.shift m) (Syn.shift d)
      (Syn.shift A) (Syn.shift F) (Syn.shift start + var 0) (var 0))

ipra_subst matchesRow [Syn.shift_subst,Syn.subst_shift,subst_entry]
ipra_subst matchesRows [Syn.shift_subst,Syn.subst_shift,subst_matchesRow]

theorem matchesRows_at {s : PTm n} (h : Γ ⊢[PRAAx] matchesRows p N m d A F s)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p N A (s+i) j ≐ entry p m F i j := by
  have e : Γ ⊢[PRAAx] matchesRow p N m d A F (s+i) i := by
    unfold matchesRows at h
    ipra_elim h at i with [hi] using [subst_matchesRow]
  unfold matchesRow at e
  ipra_elim e at j with [hj] using [subst_entry]

theorem upperPart_at (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (ha : Γ ⊢[PRAAx] lt A (size p N d)) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p m (upperPart p m t d A) i j ≐ entry p N A i j := by
  refine (vertical_top _ (lowerPart p m t d A) hp hn hi hj).eqSymm.eqTrans ?_
  ipra_rw [vertical_parts hp hn ha] using [subst_entry]

theorem lowerPart_at (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (ha : Γ ⊢[PRAAx] lt A (size p N d)) (hi : Γ ⊢[PRAAx] lt i t) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p t (lowerPart p m t d A) i j ≐ entry p N A (m+i) j := by
  refine (vertical_bottom (upperPart p m t d A) _ hp hn hi hj).eqSymm.eqTrans ?_
  ipra_rw [vertical_parts hp hn ha] using [subst_entry]

theorem upperPart_eq (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (ha : Γ ⊢[PRAAx] lt A (size p N d)) (hf : Γ ⊢[PRAAx] lt F (size p m d))
    (e : Γ ⊢[PRAAx] matchesRows p N m d A F zero) :
    Γ ⊢[PRAAx] upperPart p m t d A ≐ F := by
  refine ext hp (upperPart_lt _ _ _ _ hp) hf ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hn,ha,e] using [subst_size,subst_matchesRows,subst_entry,subst_upperPart]
  have a := matchesRows_at e hi hj
  ipra_rw [zero_add] at a using [subst_entry]
  exact (upperPart_at hp hn ha hi hj).eqTrans a

theorem lowerPart_eq (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (ha : Γ ⊢[PRAAx] lt A (size p N d)) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (e : Γ ⊢[PRAAx] matchesRows p N t d A V m) :
    Γ ⊢[PRAAx] lowerPart p m t d A ≐ V := by
  refine ext hp (lowerPart_lt _ _ _ _ hp) hv ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hn,ha,e] using [subst_size,subst_matchesRows,subst_entry,subst_lowerPart]
  exact (lowerPart_at hp hn ha hi hj).eqTrans (matchesRows_at e hi hj)

theorem vertical_eq {X Y : PTm n} (p m t d : PTm n)
    (h : Γ ⊢[PRAAx] F ≐ X) (e : Γ ⊢[PRAAx] V ≐ Y) :
    Γ ⊢[PRAAx] vertical p m t d F V ≐ vertical p m t d X Y := by
  ipra_rw [h,e] using [subst_vertical]

theorem vertical_of_rows (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (ha : Γ ⊢[PRAAx] lt A (size p N d)) (hf : Γ ⊢[PRAAx] lt F (size p m d))
    (hv : Γ ⊢[PRAAx] lt V (size p t d)) (e : Γ ⊢[PRAAx] matchesRows p N m d A F zero)
    (f : Γ ⊢[PRAAx] matchesRows p N t d A V m) :
    Γ ⊢[PRAAx] A ≐ vertical p m t d F V :=
  (vertical_parts hp hn ha).eqSymm.eqTrans
    (vertical_eq _ _ _ _ (upperPart_eq hp hn ha hf e) (lowerPart_eq hp hn ha hv f))

#print axioms vertical_of_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
